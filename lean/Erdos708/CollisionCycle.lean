import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.SetTheory.Cardinal.Finite

/-!
# The collision–cycle bound for Erdős problem 708

This formalizes the theorem and corollary in the paper's subsection
“The incidence graph”. Each input chooses a multiple in the interval.
Repeated choices can be repaired simultaneously at all powers of each
prime. The component ordering then bounds the total number of repairs.
-/
namespace Erdos708.CollisionCycle
open Finset
private def count (f : ℕ → ℕ) (S : Finset ℕ) (e : ℕ) := (S.filter (fun x => e < f x)).card

private theorem count_mono {f : ℕ → ℕ} {S T : Finset ℕ} (h : S ⊆ T) (e : ℕ) :
    count f S e ≤ count f T e := card_le_card (filter_subset_filter _ h)

private theorem largest (f : ℕ → ℕ) (k : ℕ) (S : Finset ℕ) :
    ∃ T ⊆ S, T.card ≤ k ∧ ∀ e, min k (count f S e) ≤ count f T e := by
  induction k generalizing S with
  | zero => exact ⟨∅, empty_subset _, by simp, by simp⟩
  | succ k ih =>
    rcases S.eq_empty_or_nonempty with rfl | hs
    · exact ⟨∅, Subset.rfl, by simp, fun _ => min_le_right _ _⟩
    obtain ⟨a, ha, hm⟩ := S.exists_max_image f hs
    obtain ⟨T, ht, hk, hc⟩ := ih (S.erase a)
    have hat : a ∉ T := fun h => (notMem_erase _ _) (ht h)
    refine ⟨insert a T, insert_subset ha (ht.trans (erase_subset ..)), by simp [hat]; omega, ?_⟩
    intro e
    by_cases h : e < f a
    · have hS : count f S e = count f (S.erase a) e + 1 := by
        conv_lhs => rw [← insert_erase ha]
        simp [count, filter_insert, h]
      have hT : count f (insert a T) e = count f T e + 1 := by
        simp [count, filter_insert, h, hat]
      rw [hS, hT]; have := hc e; omega
    · have hz : count f S e = 0 := by
        apply card_eq_zero.mpr
        exact filter_eq_empty_iff.mpr (fun x hx hh => h (hh.trans_le (hm x hx)))
      simp [hz]

private theorem layers (f : ℕ → ℕ) (S : Finset ℕ) (L : ℕ) (hL : ∀ x ∈ S, f x ≤ L) :
    (∑ e ∈ range L, count f S e) = ∑ x ∈ S, f x := by
  simp only [count, card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro x hx
  rw [← card_filter]
  have eq : (range L).filter (fun i => i < f x) = range (f x) := by
    ext i; simp; have := hL x hx; omega
  simp [eq]

private def valp (p x : ℕ) := x.factorization p

private theorem capacity {p : ℕ} (hp : p.Prime) (t M : ℕ) (A : Finset ℕ)
    (hA : A ⊆ Icc 1 M) (e : ℕ) :
    count (valp p) A e ≤ count (valp p) (Ioc t (t + M)) e := by
  let q := p^(e+1)
  have hq : 0 < q := pow_pos hp.pos _
  apply card_le_card_of_injOn (fun a => (t/q)*q+a)
  · intro a ha
    obtain ⟨ha, he⟩ := mem_filter.mp ha
    obtain ⟨ha1, haM⟩ := mem_Icc.mp (hA ha)
    have hqa : q ∣ a := (hp.pow_dvd_iff_le_factorization (by omega : a ≠ 0)).2 he
    have hqle := Nat.le_of_dvd ha1 hqa
    have low := Nat.mod_lt t hq
    have modid := Nat.mod_add_div t q
    rw [mul_comm q _] at modid
    have hlow : t < t/q*q+a := by omega
    have hhigh : t/q*q+a ≤ t+M := by omega
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨hlow, hhigh⟩, ?_⟩
    exact (hp.pow_dvd_iff_le_factorization (by omega : t/q*q+a ≠ 0)).1
      (dvd_add (dvd_mul_left q _) hqa)
  · intro a _ b _ hab; simpa using hab

/-- Starting with U, repair the missing prime-power thresholds. Each prime p
costs at most r(p) extra entries when every threshold lacks at most r(p)
representatives. The same chosen entries can serve several primes. -/
theorem cover_with_repairs (t M : ℕ) (A U : Finset ℕ) (hA : A ⊆ Icc 1 M)
    (hU : U ⊆ Ioc t (t + M)) (r : ℕ → ℕ)
    (h : ∀ p ∈ A.biUnion Nat.primeFactors, ∀ e,
      count (valp p) A e ≤ count (valp p) U e + r p) :
    ∃ B ⊆ Ioc t (t + M), U ⊆ B ∧ B.card ≤ U.card + ∑ p ∈ A.biUnion Nat.primeFactors, r p ∧
      (∏ a ∈ A, a) ∣ ∏ b ∈ B, b := by
  classical
  let I := Ioc t (t + M)
  let P := A.biUnion Nat.primeFactors
  choose T hT hcard hcount using fun p => largest (valp p) (r p) (I \ U)
  let B := U ∪ P.biUnion T
  have hBI : B ⊆ I := union_subset hU (biUnion_subset.mpr fun p _ => (hT p).trans sdiff_subset)
  refine ⟨B, hBI, subset_union_left, (card_union_le U (P.biUnion T)).trans (Nat.add_le_add_left
    (card_biUnion_le.trans (sum_le_sum fun p _ => hcard p)) _), ?_⟩
  have Apos (x) (hx : x ∈ A) := (mem_Icc.mp (hA hx)).1
  have Bpos (x) (hx : x ∈ B) := (mem_Ioc.mp (hBI hx)).1
  apply (Nat.factorization_le_iff_dvd (Finset.prod_ne_zero_iff.mpr fun x hx => by have := Apos x hx; omega)
    (Finset.prod_ne_zero_iff.mpr fun x hx => by have := Bpos x hx; omega)).mp
  intro p
  rw [Nat.factorization_prod_apply (fun x hx => by have := Apos x hx; omega),
    Nat.factorization_prod_apply (fun x hx => by have := Bpos x hx; omega)]
  change (∑ x ∈ A, valp p x) ≤ ∑ x ∈ B, valp p x
  by_cases hp : p ∈ P
  · obtain ⟨a, _, hpa⟩ := mem_biUnion.mp hp
    have prime := Nat.prime_of_mem_primeFactors hpa
    let L := (A ∪ B).sup (valp p)
    rw [← layers _ _ L (fun x hx => le_sup (f := valp p) (mem_union_left B hx)),
      ← layers _ _ L (fun x hx => le_sup (f := valp p) (mem_union_right A hx))]
    apply sum_le_sum
    intro e _
    have addCounts (S : Finset ℕ) (hd : Disjoint U S) :
        count (valp p) (U ∪ S) e = count (valp p) U e + count (valp p) S e := by
      simp only [count, filter_union]
      apply card_union_of_disjoint
      exact hd.mono (filter_subset ..) (filter_subset ..)
    have hi := addCounts (I \ U) disjoint_sdiff_self_right
    rw [Finset.union_sdiff_of_subset hU] at hi
    change count (valp p) I e = count (valp p) U e + count (valp p) (I \ U) e at hi
    have ht := addCounts (T p) (disjoint_sdiff_self_right.mono_right (hT p))
    have hsub : U ∪ T p ⊆ B := union_subset_union_right (subset_biUnion_of_mem T hp)
    have upper := count_mono (f := valp p) hsub e
    have cap := capacity prime t M A hA e
    change count (valp p) A e ≤ count (valp p) I e at cap
    have deficit := h p hp e
    have best := hcount p e
    change count (valp p) A e ≤ count (valp p) B e
    rcases le_total (r p) (count (valp p) (I \ U) e) with hr | hr
    · rw [min_eq_left hr] at best; omega
    · rw [min_eq_right hr] at best; omega
  · have hz : ∀ a ∈ A, valp p a = 0 := by
      intro a ha
      have hpa : p ∉ a.primeFactors := fun hpa => hp (mem_biUnion.mpr ⟨a, ha, hpa⟩)
      simpa [valp, ← Finsupp.notMem_support_iff] using hpa
    simp [sum_eq_zero hz]

/-- Enlarging a set cannot reduce the number of repeated images. -/
private theorem image_loss_le (f : ℕ → ℕ) {D S : Finset ℕ} (h : D ⊆ S) :
    D.card - (D.image f).card ≤ S.card - (S.image f).card := by
  have sub : S.image f \ D.image f ⊆ (S \ D).image f := by
    intro b hb
    obtain ⟨hb, hn⟩ := mem_sdiff.mp hb
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hb
    exact mem_image.mpr ⟨a, mem_sdiff.mpr ⟨ha, fun hd => hn (mem_image_of_mem f hd)⟩, rfl⟩
  have H := (card_le_card sub).trans card_image_le
  have H1 := card_sdiff_add_card_eq_card h
  have H2 := card_sdiff_add_card_eq_card (image_subset_image (f := f) h)
  omega

/-- Each input a chooses any interval multiple f(a). For a prime p, only
repeated choices among its inputs can require additional entries. -/
theorem anchor_cover (t M : ℕ) (A : Finset ℕ) (hA : A ⊆ Icc 1 M)
    (f : ℕ → ℕ) (hf : ∀ a ∈ A, f a ∈ Ioc t (t + M) ∧ a ∣ f a) :
    ∃ B ⊆ Ioc t (t + M), (∏ a ∈ A, a) ∣ ∏ b ∈ B, b ∧
      B.card ≤ (A.image f).card + ∑ p ∈ A.biUnion Nat.primeFactors,
        ((A.filter (fun a => p ∈ a.primeFactors)).card -
         ((A.filter (fun a => p ∈ a.primeFactors)).image f).card) := by
  classical
  let S (p : ℕ) := A.filter (fun a => p ∈ a.primeFactors)
  let r (p : ℕ) := (S p).card - ((S p).image f).card
  have hu : A.image f ⊆ Ioc t (t + M) := by
    rintro y hy
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hy
    exact (hf a ha).1
  obtain ⟨B, hBI, _, hsize, hdvd⟩ := cover_with_repairs t M A (A.image f) hA hu r (by
    intro p hp e
    let D := A.filter (fun a => e < valp p a)
    have hDS : D ⊆ S p := by
      intro a ha
      obtain ⟨ha, he⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨ha, Finsupp.mem_support_iff.mpr (by change a.factorization p ≠ 0; exact Nat.ne_of_gt (Nat.zero_lt_of_lt he))⟩
    have him : D.image f ⊆ (A.image f).filter (fun b => e < valp p b) := by
      intro b hb
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hb
      obtain ⟨ha, he⟩ := mem_filter.mp ha
      have ⟨hb, hd⟩ := hf a ha
      have hap := (mem_Icc.mp (hA ha)).1
      have hbp := (mem_Ioc.mp hb).1
      have hle := (Nat.factorization_le_iff_dvd (by omega : a ≠ 0) (by omega : f a ≠ 0)).2 hd
      exact mem_filter.mpr ⟨mem_image_of_mem f ha, he.trans_le (hle p)⟩
    have H := image_loss_le f hDS
    have H' := card_le_card him
    change D.card ≤ _ + ((S p).card - ((S p).image f).card)
    unfold count
    omega)
  exact ⟨B, hBI, hdvd, hsize⟩
/-- The distinct prime divisors of the input product for positive inputs. -/
def primes (A : Finset ℕ) := A.biUnion Nat.primeFactors
private def incidences (f : ℕ → ℕ) (A : Finset ℕ) :=
  A.biUnion (fun a => a.primeFactors.image (Prod.mk (f a)))

/-- Reading the input list from right to left, count the entries which introduce
a component without sharing any prime with an earlier entry. A spanning-tree
ordering of each incidence component makes this count equal to the component count. -/
def starts : List ℕ → ℕ
  | [] => 0
  | a :: l => starts l + if Disjoint a.primeFactors (primes l.toFinset) then 1 else 0

private theorem incidence_projections {f : ℕ → ℕ} {A : Finset ℕ} {x : ℕ × ℕ}
    (hx : x ∈ incidences f A) : x.1 ∈ A.image f ∧ x.2 ∈ primes A := by
  obtain ⟨a, ha, hp⟩ := mem_biUnion.mp hx
  obtain ⟨p, hpa, rfl⟩ := mem_image.mp hp
  exact ⟨mem_image_of_mem f ha, mem_biUnion.mpr ⟨a, ha, hpa⟩⟩

private theorem projection_bound (f : ℕ → ℕ) (l : List ℕ) :
    (l.toFinset.image f).card + (primes l.toFinset).card ≤
    (incidences f l.toFinset).card + starts l := by
  induction l with
  | nil => simp [primes, incidences, starts]
  | cons a l ih =>
    let T := l.toFinset
    let P := primes T
    let Q := a.primeFactors
    let U := T.image f
    let W := incidences f T
    let L := Q.image (Prod.mk (f a))
    have inj : Function.Injective (Prod.mk (f a) : ℕ → ℕ × ℕ) := fun _ _ h => congrArg Prod.snd h
    have old : U.card + P.card ≤ W.card + starts l := ih
    simp only [List.toFinset_cons, image_insert, primes, incidences, biUnion_insert, starts]
    change (insert (f a) U).card + (Q ∪ P).card ≤
      (L ∪ W).card + (starts l + if Disjoint Q P then 1 else 0)
    have hP := card_sdiff_add_card Q P
    have hW := card_sdiff_add_card L W
    have hL : L.card = Q.card := card_image_of_injective _ inj
    by_cases hu : f a ∈ U
    · rw [insert_eq_of_mem hu]
      have sub : (Q \ P).image (Prod.mk (f a)) ⊆ L \ W := by
        intro x hx
        obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
        obtain ⟨hq, hn⟩ := mem_sdiff.mp hp
        exact mem_sdiff.mpr ⟨mem_image_of_mem _ hq, fun hw => hn (incidence_projections hw).2⟩
      have more := card_le_card sub
      rw [card_image_of_injective _ inj] at more
      omega
    · rw [card_insert_of_notMem hu]
      have disj : Disjoint L W := by
        apply disjoint_left.mpr
        intro x hx hw
        obtain ⟨p, _, rfl⟩ := mem_image.mp hx
        exact hu (incidence_projections hw).1
      rw [card_union_of_disjoint disj, hL]
      by_cases hd : Disjoint Q P
      · rw [ite_eq_left hd]; have := card_union_le Q P; omega
      · rw [ite_eq_right hd]
        obtain ⟨p, hq, hp⟩ := not_disjoint_iff.mp hd
        have hI : 0 < (Q ∩ P).card := card_pos.mpr ⟨p, mem_inter.mpr ⟨hq, hp⟩⟩
        have := card_union_add_card_inter Q P
        omega

private theorem incidence_count (f : ℕ → ℕ) (A : Finset ℕ) :
    (incidences f A).card =
      ∑ p ∈ primes A, ((A.filter (fun a => p ∈ a.primeFactors)).image f).card := by
  rw [card_eq_sum_card_fiberwise (f := Prod.snd) (t := primes A)
    (fun x hx => (incidence_projections (f := f) (A := A) hx).2)]
  apply sum_congr rfl
  intro p _
  let D := (A.filter (fun a => p ∈ a.primeFactors)).image f
  have heq : ((incidences f A).filter (fun x => x.2 = p)) = D.image (fun b => (b, p)) := by
    ext x
    rcases x with ⟨b, q⟩
    constructor
    · intro hx
      obtain ⟨hinc, rfl⟩ := mem_filter.mp hx
      obtain ⟨a, ha, hh⟩ := mem_biUnion.mp hinc
      obtain ⟨s, hs, eq⟩ := mem_image.mp hh
      cases eq
      exact mem_image.mpr ⟨f a, mem_image.mpr ⟨a, mem_filter.mpr ⟨ha, hs⟩, rfl⟩, rfl⟩
    · intro hx
      obtain ⟨b', hb, eq⟩ := mem_image.mp hx
      cases eq
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hb
      obtain ⟨ha, hp⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨a, ha, mem_image_of_mem _ hp⟩, rfl⟩
  rw [heq, card_image_of_injective _ (fun x y h => congrArg Prod.fst h)]

/-- In a spanning-tree order this reads |B| + #primes ≤ #incidences + #components,
equivalently |B| ≤ |A| plus the cycle rank of the input-prime graph. -/
theorem ordered_incidence_cover (t M : ℕ) (l : List ℕ) (hA : l.toFinset ⊆ Icc 1 M) :
    ∃ B ⊆ Ioc t (t + M), (∏ a ∈ l.toFinset, a) ∣ ∏ b ∈ B, b ∧
      B.card + (l.toFinset.biUnion Nat.primeFactors).card ≤
        (∑ a ∈ l.toFinset, a.primeFactors.card) + starts l := by
  classical
  let A := l.toFinset
  let f (a : ℕ) := (t / a + 1) * a
  have hf (a) (ha : a ∈ A) : f a ∈ Ioc t (t + M) ∧ a ∣ f a := by
    obtain ⟨hpos, hmax⟩ := mem_Icc.mp (hA ha)
    have hm := Nat.mod_lt t (by omega : a > 0)
    have ht := Nat.mod_add_div t a
    rw [mul_comm a _] at ht
    refine ⟨mem_Ioc.mpr ?_, dvd_mul_left ..⟩
    dsimp [f]; rw [Nat.add_mul, one_mul]; omega
  obtain ⟨B, hBI, hd, hsize⟩ := anchor_cover t M A hA f hf
  let S (p : ℕ) := A.filter (fun a => p ∈ a.primeFactors)
  have hc : (∑ p ∈ primes A, ((S p).card - ((S p).image f).card)) +
      (incidences f A).card = ∑ p ∈ primes A, (S p).card := by
    rw [incidence_count, ← sum_add_distrib]
    apply sum_congr rfl
    intro p _
    exact Nat.sub_add_cancel card_image_le
  have total : (∑ p ∈ primes A, (S p).card) = ∑ a ∈ A, a.primeFactors.card := by
    simp only [S, card_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro a ha
    rw [← card_filter]
    congr 1
    ext p
    exact mem_filter.trans (and_iff_right_of_imp (fun hp => mem_biUnion.mpr ⟨a, ha, hp⟩))
  have proj := projection_bound f l
  change (A.image f).card + (primes A).card ≤ (incidences f A).card + starts l at proj
  change B.card ≤ (A.image f).card + ∑ p ∈ primes A, ((S p).card - ((S p).image f).card) at hsize
  refine ⟨B, hBI, hd, ?_⟩
  change B.card + (primes A).card ≤ (∑ a ∈ A, a.primeFactors.card) + starts l
  omega

/-- Inputs and primes are separate vertex classes, even when an input is prime. -/
def incidenceGraph (A : Finset ℕ) : SimpleGraph (A ⊕ ↥(primes A)) where
  Adj
    | .inl a, .inr p | .inr p, .inl a => p.val ∈ a.val.primeFactors
    | _, _ => False
  symm := ⟨by intro u v; cases u <;> cases v <;> exact id⟩
  loopless := ⟨by intro u; cases u <;> exact id⟩

private abbrev component {A : Finset ℕ} (a : A) :=
  (incidenceGraph A).connectedComponentMk (.inl a)

private theorem component_surjective (A : Finset ℕ) :
    Function.Surjective (component (A := A)) := by
  intro c
  induction c using SimpleGraph.ConnectedComponent.ind with
  | h v =>
    cases v with
    | inl a => exact ⟨a, rfl⟩
    | inr p =>
      obtain ⟨a, ha, hp⟩ := mem_biUnion.mp p.property
      exact ⟨⟨a, ha⟩, SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
        (show (incidenceGraph A).Adj (.inl ⟨a, ha⟩) (.inr p) from hp)⟩

private def values {A : Finset ℕ} (T : Finset A) := T.image Subtype.val

open scoped Classical

private theorem component_of_shared {A : Finset ℕ} {a : A} {T : Finset A}
    (shared : ¬ Disjoint a.val.primeFactors (primes (values T))) :
    component a ∈ T.image component := by
  classical
  obtain ⟨p, hpa, hp⟩ := not_disjoint_iff.mp shared
  obtain ⟨b, hb, hpb⟩ := mem_biUnion.mp hp
  obtain ⟨b, hbT, rfl⟩ := mem_image.mp hb
  let v : ↥(primes A) := ⟨p, mem_biUnion.mpr ⟨a.val, a.property, hpa⟩⟩
  have ha' : (incidenceGraph A).Adj (.inl a) (.inr v) := hpa
  have hb' : (incidenceGraph A).Adj (.inl b) (.inr v) := hpb
  have reach := hb'.reachable.trans ha'.reachable.symm
  exact mem_image.mpr ⟨b, hbT, SimpleGraph.ConnectedComponent.sound (G := incidenceGraph A)
    (v := .inl b) (w := .inl a) reach⟩

/-- If no unvisited input shares a prime with the visited set, a walk
starting there cannot reach an unvisited input. -/
private theorem fresh_component {A : Finset ℕ} {T : Finset A}
    (closed : ∀ a : A, a ∉ T → Disjoint a.val.primeFactors (primes (values T)))
    {a : A} (ha : a ∉ T) : component a ∉ T.image component := by
  classical
  rintro h
  obtain ⟨b, hb, eq⟩ := mem_image.mp h
  let visited : A ⊕ ↥(primes A) → Prop := Sum.elim (· ∈ T) (fun p => p.val ∈ primes (values T))
  have step {u v} (adj : (incidenceGraph A).Adj u v) : visited u → visited v := by
    cases u with
    | inl i =>
      cases v with
      | inl j => exact False.elim adj
      | inr p => intro hi; exact mem_biUnion.mpr ⟨i.val, mem_image_of_mem _ hi, adj⟩
    | inr p =>
      cases v with
      | inr q => exact False.elim adj
      | inl i =>
        intro hp
        by_contra hi
        exact disjoint_left.mp (closed i hi) adj hp
  have path := ((incidenceGraph A).reachable_iff_reflTransGen _ _).mp
    (SimpleGraph.ConnectedComponent.exact eq)
  have carry {u v} (walk : Relation.ReflTransGen (incidenceGraph A).Adj u v) :
      visited u → visited v := by
    induction walk with
    | refl => exact id
    | tail _ adj ih => exact (step adj) ∘ ih
  exact ha (carry path hb)

/-- Read from right to left, this enumeration starts exactly once per connected component. -/
theorem exists_component_order (A : Finset ℕ) :
    ∃ l : List ℕ, l.Nodup ∧ l.toFinset = A ∧
      starts l = Nat.card (incidenceGraph A).ConnectedComponent := by
  classical
  let := Fintype.ofFinite (incidenceGraph A).ConnectedComponent
  suffices grow : ∀ k (T : Finset A) (l : List ℕ), T.card + k = A.card →
      l.Nodup → l.toFinset = values T → starts l = (T.image component).card →
      ∃ s : List ℕ, s.Nodup ∧ s.toFinset = A ∧
        starts s = Nat.card (incidenceGraph A).ConnectedComponent by
    exact grow A.card ∅ [] (by simp) (by simp) (by simp [values]) (by simp [starts])
  intro k
  induction k with
  | zero =>
    intro T l hsize hn he hs
    have hu : T = univ := T.eq_univ_of_card (by simpa using hsize)
    subst T
    have allC : (univ : Finset A).image component = univ :=
      image_univ_of_surjective (component_surjective A)
    rw [allC, card_univ] at hs
    exact ⟨l, hn, by simpa [values] using he, by simpa only [Nat.card_eq_fintype_card] using hs⟩
  | succ k ih =>
    intro T l hsize hn he hs
    have add (a : A) (ha : a ∉ T)
        (eq : Disjoint a.val.primeFactors (primes (values T)) ↔ component a ∉ T.image component) :
        ∃ s : List ℕ, s.Nodup ∧ s.toFinset = A ∧
          starts s = Nat.card (incidenceGraph A).ConnectedComponent := by
      have fresh : a.val ∉ l := by
        intro hl
        have hval : a.val ∈ values T := he ▸ List.mem_toFinset.mpr hl
        obtain ⟨b, hb, hba⟩ := mem_image.mp hval
        exact ha (Subtype.ext hba ▸ hb)
      apply ih (insert a T) (a.val :: l)
      · rw [card_insert_of_notMem ha]; omega
      · exact List.nodup_cons.mpr ⟨fresh, hn⟩
      · simp [he, values]
      · simp only [starts, he, hs, image_insert]
        by_cases hd : Disjoint a.val.primeFactors (primes (values T))
        · rw [ite_eq_left hd, card_insert_of_notMem (eq.mp hd)]
        · rw [ite_eq_right hd, insert_eq_of_mem (by simpa only [not_not] using mt eq.mpr hd), Nat.add_zero]
    by_cases frontier : ∃ a : A, a ∉ T ∧ ¬ Disjoint a.val.primeFactors (primes (values T))
    · obtain ⟨a, ha, shared⟩ := frontier
      exact add a ha (iff_of_false shared (not_not_intro (component_of_shared shared)))
    · have closed (a : A) (ha : a ∉ T) : Disjoint a.val.primeFactors (primes (values T)) := by
        by_contra shared
        exact frontier ⟨a, ha, shared⟩
      have smaller : T ≠ univ := by intro h; simp [h] at hsize
      obtain ⟨a, ha⟩ : ∃ a : A, a ∉ T := by
        by_contra! h
        exact smaller (Finset.eq_univ_iff_forall.mpr h)
      exact add a ha (iff_of_true (closed a ha) (fresh_component closed ha))

/-- Cycle rank E + c - V of the input–prime incidence graph. -/
noncomputable def cycleRank (A : Finset ℕ) : ℕ :=
  (∑ a ∈ A, a.primeFactors.card) + Nat.card (incidenceGraph A).ConnectedComponent -
    (A.card + (primes A).card)

/-- Chen's collision–cycle theorem for an interval of length M. -/
theorem collision_cycle_bound (A : Finset ℕ) (M x : ℕ) (hA : A ⊆ Icc 1 M) :
    ∃ B ⊆ Icc (x + 1) (x + M), B.card ≤ A.card + cycleRank A ∧
      (∏ a ∈ A, a) ∣ ∏ b ∈ B, b := by
  obtain ⟨l, _, hl, hs⟩ := exists_component_order A
  obtain ⟨B, hB, hd, hsize⟩ := ordered_incidence_cover x M l (hl ▸ hA)
  rw [hl, hs] at hsize
  rw [hl] at hd
  refine ⟨B, fun _ hb => mem_Icc.mpr (mem_Ioc.mp (hB hb)), ?_, hd⟩
  change B.card + (primes A).card ≤ _ at hsize
  unfold cycleRank
  omega

/-- The paper's 2n corollary when the cycle rank is at most the number of inputs. -/
theorem two_n_of_cycleRank_le (A : Finset ℕ) (M x : ℕ) (hA : A ⊆ Icc 1 M)
    (h : cycleRank A ≤ A.card) :
    ∃ B ⊆ Icc (x + 1) (x + M), B.card ≤ 2 * A.card ∧ (∏ a ∈ A, a) ∣ ∏ b ∈ B, b := by
  obtain ⟨B, hB, hsize, hd⟩ := collision_cycle_bound A M x hA
  exact ⟨B, hB, by omega, hd⟩

end Erdos708.CollisionCycle

/-- info: 'Erdos708.CollisionCycle.collision_cycle_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Erdos708.CollisionCycle.collision_cycle_bound

/-- info: 'Erdos708.CollisionCycle.two_n_of_cycleRank_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Erdos708.CollisionCycle.two_n_of_cycleRank_le
