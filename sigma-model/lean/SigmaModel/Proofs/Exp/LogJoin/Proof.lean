module

public import SigmaModel.Statements.Exp.Log
import SigmaModel.Proofs.Exp.Joining.Proof
import SigmaModel.Proofs.Obs.Loads.LoadSize
import SigmaModel.Proofs.Bg.Polymer.Mayer.Local

/-!
# LogJoinBounds (L1703-L1719, L1729-L1739)

First bound connected selections, then unanchored background tuples and their grouped
exponential corrections. Apply the connected-set estimate once more to the corrections
and marked selections, with twice the bound per item.
-/

public section

open Classical Finset

namespace SigmaModel

open Bg.Polymer

namespace ExpLogJoin

variable {G Λ : Type} [AddCommGroup G]

private noncomputable def fillSupport {I : Type} (supp : I → Finset G) (i : I) :
    Finset G := if (supp i).Nonempty then supp i else {0}

private theorem fill_nonempty {I : Type} (supp : I → Finset G) (i : I) :
    (fillSupport supp i).Nonempty := by
  unfold fillSupport
  split <;> simp_all

omit [AddCommGroup G] in
private theorem nonempty_union {I : Type} {supp : I → Finset G} {D : Finset I}
    (h : connected supp D) (hs : ∀ i ∈ D, (supp i).Nonempty) :
    (supportUnion supp D).Nonempty := by
  obtain ⟨⟨i, hi⟩⟩ := h.nonempty
  obtain ⟨y, hy⟩ := hs i hi
  exact ⟨y, mem_biUnion.mpr ⟨i, hi, hy⟩⟩

private theorem fill_site {I : Type} {T : Periods G} {M : ℕ} {s δ : ℝ}
    {supp : I → Finset G} {b : I → ℝ}
    (h : SiteLe T M s supp b δ) (hz : ∀ i, ¬ (supp i).Nonempty → b i = 0) :
    SiteLe T M s (fillSupport supp) b δ := by
  intro y Y hy
  let Z := Y.filter fun i => (supp i).Nonempty
  calc
    _ = ∑ i ∈ Z, Real.exp (s * T.load M (supp i)) * b i := by
      rw [sum_filter]
      apply sum_congr rfl
      intro i hi
      by_cases hn : (supp i).Nonempty
      · simp [fillSupport, hn]
      · simp [hn, hz i hn]
    _ ≤ δ := h y Z fun i hi => by
      obtain ⟨hi', hn⟩ := mem_filter.mp hi
      simpa [fillSupport, hn] using hy i hi'

private theorem fill_union {I : Type} (supp : I → Finset G) (D : Finset I)
    (hn : ∀ i ∈ D, (supp i).Nonempty) :
    supportUnion (fillSupport supp) D = supportUnion supp D := by
  unfold supportUnion
  exact biUnion_congr rfl fun i hi => ite_eq_left (hn i hi)

private theorem fill_connected {I : Type} (supp : I → Finset G) (D : Finset I)
    (hn : ∀ i ∈ D, (supp i).Nonempty) (hc : connected supp D) :
    connected (fillSupport supp) D := by
  have he : (overlapGraph (fillSupport supp)).induce (D : Set I) =
      (overlapGraph supp).induce (D : Set I) := by
    ext a b
    simp [overlapGraph, SimpleGraph.fromRel, fillSupport, hn a a.property, hn b b.property]
  unfold connected at *
  rwa [he]

private theorem exp_ge_one {s : ℝ} (hs : 0 ≤ s) (k : ℕ) :
    1 ≤ Real.exp (s * k) := Real.one_le_exp (by positivity)

private noncomputable def fiberWeight {I K : Type} (key : I → K) (b : I → ℝ)
    (k : K) (i : I) : ℝ := if key i = k then b i else 0

private theorem site_fiber {I K : Type} {T : Periods G} {M : ℕ} {s δ : ℝ}
    {supp : K → Finset G} (key : I → K) (b : I → ℝ)
    (hs : 0 ≤ s) (hb : ∀ i, 0 ≤ b i)
    (hsite : SiteLe T M s (supp ∘ key) b δ)
    (k : K) (hk : (supp k).Nonempty) :
    Summable (fiberWeight key b k) := by
  unfold fiberWeight
  obtain ⟨y, hy⟩ := hk
  apply summable_of_sum_le (c := δ)
  · intro i
    change 0 ≤ (if key i = k then b i else 0)
    split <;> simp [hb]
  · intro Y
    rw [← sum_filter]
    refine (sum_le_sum fun i hi => ?_).trans
      (hsite y (Y.filter fun i => key i = k) fun i hi => by
        simpa [(mem_filter.mp hi).2] using hy)
    exact le_mul_of_one_le_left (hb i) (exp_ge_one hs _)

private theorem site_group {I K : Type} {T : Periods G} {M : ℕ} {s δ : ℝ}
    {supp : K → Finset G} (key : I → K) (b : I → ℝ)
    (hs : 0 ≤ s) (hb : ∀ i, 0 ≤ b i)
    (hsite : SiteLe T M s (supp ∘ key) b δ) :
    SiteLe T M s supp (fun k => ∑' i, fiberWeight key b k i) δ := by
  intro y Y hy
  have hsum (k : K) (hk : k ∈ Y) := site_fiber key b hs hb hsite k ⟨y, hy k hk⟩
  have hs' (k : K) (hk : k ∈ Y) :
      Summable fun i => Real.exp (s * T.load M (supp k)) *
        fiberWeight key b k i := (hsum k hk).mul_left _
  simp_rw [← tsum_mul_left]
  rw [← Summable.tsum_finsetSum hs']
  apply Real.tsum_le_of_sum_le
  · intro i
    change 0 ≤ ∑ k ∈ Y, Real.exp (s * T.load M (supp k)) *
      (if key i = k then b i else 0)
    exact sum_nonneg fun k _ => mul_nonneg (Real.exp_pos _).le (by split <;> simp [hb])
  · intro Z
    have he (i : I) : (∑ k ∈ Y, Real.exp (s * T.load M (supp k)) *
        (if key i = k then b i else 0)) =
        if key i ∈ Y then Real.exp (s * T.load M (supp (key i))) * b i else 0 := by
      by_cases hi : key i ∈ Y
      · rw [ite_eq_left hi, sum_eq_single (key i)]
        · simp
        · intro k _ hk
          simp [Ne.symm hk]
        · simp [hi]
      · rw [ite_eq_right hi]
        apply sum_eq_zero
        intro k hk
        have hne : key i ≠ k := fun h => hi (h ▸ hk)
        simp [hne]
    simp_rw [fiberWeight, he]
    rw [← sum_filter]
    exact hsite y _ fun i hi => hy _ (mem_filter.mp hi).2


section Selections

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
variable (S : Selections 𝕜 n G Λ) (T : Periods G) (M m : ℕ)
variable (Q X : ℝ) (a : Λ → ℝ)

private noncomputable def selectionBound (C : Finset Λ) : ℝ :=
  if connected S.supp C then
    Q * (2 ^ m * X ^ m) *
      ((∑ l ∈ C, (T.load M (S.supp l) : ℝ)) ^ m * ∏ l ∈ C, a l)
  else 0

private theorem selection_nonneg (hQ : 0 ≤ Q) (hX : 0 ≤ X) (ha : ∀ l, 0 ≤ a l)
    (C : Finset Λ) : 0 ≤ selectionBound S T M m Q X a C := by
  unfold selectionBound
  split
  · exact mul_nonneg (by positivity) (mul_nonneg (by positivity)
      (prod_nonneg fun l _ => ha l))
  · exact le_rfl

private theorem selection_support_nonempty {u : ℝ} (hS : S.IsLocal T u)
    {C : Finset Λ} (hc : connected S.supp C) : (S.support C).Nonempty :=
  nonempty_union hc fun l _ => hS.supp_nonempty l

private theorem selection_site {s K ε : ℝ}
    (hjoin : ∀ (y : G) (Y : Finset (Finset Λ)),
      (∀ D ∈ Y, connected S.supp D ∧ y ∈ supportUnion S.supp D) →
      ∑ D ∈ Y, Real.exp (s * T.load M (supportUnion S.supp D)) *
        (∑ l ∈ D, (T.load M (S.supp l) : ℝ)) ^ m * ∏ l ∈ D, a l ≤ K * ε)
    (hQ : 0 ≤ Q) (hX : 0 ≤ X) :
    SiteLe T M s S.support (selectionBound S T M m Q X a)
      (K * 2 ^ m * Q * X ^ m * ε) := by
  intro y Y hy
  let Z := Y.filter (connected S.supp)
  calc
    _ = Q * (2 ^ m * X ^ m) *
        (∑ C ∈ Z, Real.exp (s * T.load M (S.support C)) *
          (∑ l ∈ C, (T.load M (S.supp l) : ℝ)) ^ m * ∏ l ∈ C, a l) := by
      rw [mul_sum, sum_filter]
      apply sum_congr rfl
      intro C _
      by_cases hc : connected S.supp C
      · simp [selectionBound, hc]; ring
      · simp [selectionBound, hc]
    _ ≤ Q * (2 ^ m * X ^ m) * (K * ε) :=
      mul_le_mul_of_nonneg_left (hjoin y Z fun C hC =>
        ⟨(mem_filter.mp hC).2, hy C (mem_filter.mp hC).1⟩) (by positivity)
    _ = _ := by ring

private theorem selection_value_le (hM : 1 ≤ M) (hQ : 0 ≤ Q) (hX : 1 ≤ X)
    (ha : ∀ l, 0 ≤ a l) {C : Finset Λ} (hc : connected S.supp C) :
    Q * (X + ∑ l ∈ C, (T.load M (S.supp l) : ℝ)) ^ m * ∏ l ∈ C, a l ≤
      selectionBound S T M m Q X a C := by
  let H := ∑ l ∈ C, (T.load M (S.supp l) : ℝ)
  obtain ⟨⟨l, hl⟩⟩ := hc.nonempty
  obtain ⟨_, _, hload⟩ := LoadSize.proof
  have hH : 1 ≤ H := by
    have h1 : (1 : ℝ) ≤ T.load M (S.supp l) := by
      exact_mod_cast (hload G T M (S.supp l) hM).1
    exact h1.trans (single_le_sum (fun i _ => Nat.cast_nonneg (T.load M (S.supp i))) hl)
  have hp : X + H ≤ 2 * X * H := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hX) (sub_nonneg.mpr hH)]
  have hpow := pow_le_pow_left₀ (by linarith : 0 ≤ X + H) hp m
  rw [selectionBound, ite_eq_left hc]
  change Q * (X + H) ^ m * _ ≤ Q * (2 ^ m * X ^ m) * (H ^ m * _)
  rw [mul_pow, mul_pow] at hpow
  calc
    _ ≤ Q * ((2 ^ m * X ^ m) * H ^ m) * (∏ l ∈ C, a l) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hQ)
        (prod_nonneg fun l _ => ha l)
    _ = _ := by ring

private theorem short_jet_value {u : ℝ} {r : ℕ} {o : G} {E : Finset (EdgeOf G)}
    {f : Config G n → 𝕜} {B : ℝ} (h : T.JetLe r u o E f B) (hu : 0 < u)
    (V : Config G n) (hv : T.Short u E V) : ‖f V‖ ≤ B := by
  obtain ⟨b, hb, hj⟩ := h
  have hshort e (he : e ∈ E) := (hv e he).trans_lt (by linarith : u < 4 * u)
  have hzero (k : ℕ) (hk : k ≤ r) := hj k hk V hshort 0 (by
    intro j x v
    simp only [Pi.zero_apply, ZeroMemClass.coe_zero, map_zero, LinearMap.zero_apply, norm_zero]
    positivity)
  have hbound := hzero 0 (Nat.zero_le r)
  rw [iteratedFDeriv_zero_apply] at hbound
  have hrot : rotateSpins (0 : Fin 0 → G → Skew n) 0 V = V := by
    funext x
    apply Subtype.ext
    simp [rotateSpins, skewRot]
  change ‖f (rotateSpins (0 : Fin 0 → G → Skew n) 0 V)‖ ≤ b 0 at hbound
  rw [hrot] at hbound
  exact hbound.trans ((single_le_sum (fun k hk =>
    (norm_nonneg _).trans (hzero k (by simpa using hk))) (by simp)).trans hb)

end Selections


section Tuples

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
variable (S : Selections 𝕜 n G Λ) (T : Periods G)

private def tupleGood (c : Tuple (Finset Λ)) : Prop :=
  (∀ i, connected S.supp (c.2 i)) ∧ (tupleGraph S.support c).Connected

private noncomputable def tupleBound (b : Finset Λ → ℝ) (c : Tuple (Finset Λ)) : ℝ :=
  if tupleGood S c then
    factorialWeight c * |(ursell (tupleGraph S.support c) : ℝ)| * ∏ i, b (c.2 i)
  else 0

omit [AddCommGroup G] in
private theorem tuple_nonneg (b : Finset Λ → ℝ) (hb : ∀ C, 0 ≤ b C)
    (c : Tuple (Finset Λ)) : 0 ≤ tupleBound S b c := by
  unfold tupleBound
  split
  · exact mul_nonneg (by unfold factorialWeight; positivity) (prod_nonneg fun i _ => hb _)
  · exact le_rfl

private theorem tuple_support_nonempty {u : ℝ} (hS : S.IsLocal T u)
    {c : Tuple (Finset Λ)} (hc : tupleGood S c) : (S.tupleSupp c).Nonempty := by
  obtain ⟨y, hy⟩ := selection_support_nonempty S T hS (hc.1 0)
  exact ⟨y, mem_biUnion.mpr ⟨0, mem_univ _, hy⟩⟩

private theorem tuple_site {M : ℕ} {u s δ : ℝ} (hS : S.IsLocal T u)
    (b : Finset Λ → ℝ)
    (hj : ∀ (y : G) (Y : Finset (Tuple (Finset Λ))),
        (∀ c ∈ Y, (tupleGraph (fillSupport S.support) c).Connected ∧
          y ∈ tupleSupport (fillSupport S.support) c) →
        ∑ c ∈ Y, Real.exp (s * T.load M (tupleSupport (fillSupport S.support) c)) *
          (∑ i, (T.load M (fillSupport S.support (c.2 i)) : ℝ)) ^ (0 : ℕ) *
          factorialWeight c * |(ursell (tupleGraph (fillSupport S.support) c) : ℝ)| *
          ∏ i, b (c.2 i) ≤ δ) :
    SiteLe T M s S.tupleSupp (tupleBound S b) δ := by
  intro y Y hy
  let Z := Y.filter (tupleGood S)
  have hf (c : Tuple (Finset Λ)) (hc : tupleGood S c) :
      fillSupport S.support ∘ c.2 = S.support ∘ c.2 := by
    funext i
    exact ite_eq_left (selection_support_nonempty S T hS (hc.1 i))
  have hg (c : Tuple (Finset Λ)) (hc : tupleGood S c) :
      tupleGraph (fillSupport S.support) c = tupleGraph S.support c := by
    unfold tupleGraph
    rw [hf c hc]
  have hsupp (c : Tuple (Finset Λ)) (hc : tupleGood S c) :
      tupleSupport (fillSupport S.support) c = S.tupleSupp c := by
    unfold Selections.tupleSupp tupleSupport
    exact congrArg (fun f : Fin (c.1 + 1) → Finset G => univ.biUnion f) (hf c hc)
  calc
    _ = ∑ c ∈ Z, Real.exp (s * T.load M (tupleSupport (fillSupport S.support) c)) *
        (∑ i, (T.load M (fillSupport S.support (c.2 i)) : ℝ)) ^ (0 : ℕ) *
        factorialWeight c * |(ursell (tupleGraph (fillSupport S.support) c) : ℝ)| *
        ∏ i, b (c.2 i) := by
      rw [sum_filter]
      apply sum_congr rfl
      intro c _
      by_cases hc : tupleGood S c
      · simp [tupleBound, hc, hg c hc, hsupp c hc]
        ring
      · simp [tupleBound, hc]
    _ ≤ δ := hj y Z fun c hc => by
      obtain ⟨hcY, hc'⟩ := mem_filter.mp hc
      rw [hg c hc', hsupp c hc']
      exact ⟨hc'.2, hy c hcY⟩

private theorem tuple_anchor_nonneg {u : ℝ} (hS : S.IsLocal T u)
    (c : Tuple (Finset Λ)) (o : G) : 0 ≤ S.tupleAnchor c o := by
  unfold Selections.tupleAnchor
  exact div_nonneg (sum_nonneg fun i _ => sum_nonneg fun l _ => hS.anchor_nonneg l o)
    (sum_nonneg fun i _ => Nat.cast_nonneg _)

private theorem tuple_anchor_sum_le {u : ℝ} (hS : S.IsLocal T u)
    (c : Tuple (Finset Λ)) (P : Finset G) :
    ∑ o ∈ P, S.tupleAnchor c o ≤ 1 := by
  have ha l : ∑ o ∈ P, S.anchor l o ≤ 1 := by
    rw [← hS.anchor_sum l]
    calc
      _ ≤ ∑ o ∈ P ∪ S.supp l, S.anchor l o :=
        sum_le_sum_of_subset_of_nonneg subset_union_left (fun o _ _ => hS.anchor_nonneg l o)
      _ = _ := by
        symm
        apply sum_subset subset_union_right
        intro o _ ho
        by_contra hn
        exact ho (hS.anchor_mem l o hn)
  let d := ∑ i, ((c.2 i).card : ℝ)
  have hd : 0 ≤ d := sum_nonneg fun i _ => Nat.cast_nonneg _
  change ∑ o ∈ P, (∑ i, ∑ l ∈ c.2 i, S.anchor l o) / d ≤ 1
  rw [← sum_div]
  by_cases hz : d = 0
  · simp [hz]
  · apply (div_le_iff₀ (lt_of_le_of_ne hd (Ne.symm hz))).2
    rw [one_mul, sum_comm]
    apply sum_le_sum
    intro i _
    rw [sum_comm]
    simpa using (sum_le_sum fun l (_ : l ∈ c.2 i) => ha l)

private theorem smooth_value_le {u Q X : ℝ} {r M m : ℕ} {a : Λ → ℝ}
    (hS : S.IsLocal T u) (hB : S.HasBounds T u r M Q X m a)
    (hu : 0 < u) (hM : 1 ≤ M) (hQ : 0 ≤ Q) (hX : 1 ≤ X)
    (o : G) (P : Finset G) (E : Finset (EdgeOf G)) (V : Config G n)
    (hv : T.Short u E V) (c : Tuple (Finset Λ)) :
    ‖S.smoothSummand T (fun _ => True) o P E c V‖ ≤
      S.tupleAnchor c o *
        (if (S.tupleSupp c, S.tupleGraphOf T c) = (P, E) then
          tupleBound S (selectionBound S T M m Q X a) c else 0) := by
  have hb := selection_nonneg S T M m Q X a hQ (zero_le_one.trans hX) hB.nonneg
  have ht := tuple_nonneg S _ hb c
  have ha := tuple_anchor_nonneg S T hS c o
  unfold Selections.smoothSummand
  split
  · rename_i hc
    obtain ⟨hbase, _, hP, hE⟩ := hc
    rw [ite_eq_left (Prod.ext hP hE), norm_mul, RCLike.norm_ofReal, abs_of_nonneg ha]
    apply mul_le_mul_of_nonneg_left _ ha
    by_cases hconn : (tupleGraph S.support c).Connected
    · rw [tupleBound, ite_eq_left (show tupleGood S c from
          ⟨fun i => (hbase i).1, hconn⟩), Selections.tupleWeight,
        norm_mul, RCLike.norm_ofReal, abs_mul,
        abs_of_nonneg (by unfold factorialWeight; positivity), norm_prod]
      refine mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun i _ => norm_nonneg _) (fun i _ => ?_))
        (mul_nonneg (by unfold factorialWeight; positivity) (abs_nonneg _))
      obtain ⟨p, hp⟩ := selection_support_nonempty S T hS (hbase i).1
      have hs : T.Short u (S.graph T (c.2 i)) V := fun f hf =>
        hv f (hE ▸ mem_biUnion.mpr ⟨i, mem_univ _, hf⟩)
      exact (short_jet_value T (hB.jet _ (hbase i) p hp) hu V hs).trans
        (selection_value_le S T M m Q X a hM hQ hX hB.nonneg (hbase i).1)
    · simp [Selections.tupleWeight, Bg.Mayer.ursell_disconnected _ hconn, tupleBound,
        tupleGood, hconn]
  · rw [norm_zero]
    exact mul_nonneg ha (by split <;> simp [ht])

end Tuples


section Corrections

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
variable (S : Selections 𝕜 n G Λ) (T : Periods G)

private noncomputable def tupleKey (c : Tuple (Finset Λ)) : Selections.CorrKey G :=
  (S.tupleSupp c, S.tupleGraphOf T c)

private noncomputable def corrMass (b : Finset Λ → ℝ) (k : Selections.CorrKey G) : ℝ :=
  ∑' c, fiberWeight (tupleKey S T) (tupleBound S b) k c

private theorem mass_nonneg (b : Finset Λ → ℝ) (hb : ∀ C, 0 ≤ b C)
    (k : Selections.CorrKey G) : 0 ≤ corrMass S T b k := by
  apply tsum_nonneg
  intro c
  unfold fiberWeight
  split <;> simp [tuple_nonneg S b hb]

private theorem site_point {I : Type} {M : ℕ} {s δ : ℝ} {supp : I → Finset G}
    {b : I → ℝ} (hs : 0 ≤ s) (hb : ∀ i, 0 ≤ b i)
    (hsite : SiteLe T M s supp b δ) (i : I) (hi : (supp i).Nonempty) :
    b i ≤ δ := by
  obtain ⟨y, hy⟩ := hi
  exact (le_mul_of_one_le_left (hb i) (exp_ge_one hs _)).trans
    (by simpa using hsite y {i} (by simpa using hy))

private theorem norm_exp_sub_one {x : 𝕜} (hx : ‖x‖ ≤ 1) :
    ‖NormedSpace.exp x - 1‖ ≤ 2 * ‖x‖ := by
  have hex : ∃ φ : 𝕜 →+* ℂ, ∀ z, ‖φ z‖ = ‖z‖ := by
    rcases RCLike.I_eq_zero_or_im_I_eq_one (K := 𝕜) with h | h
    · refine ⟨Complex.ofRealHom.comp (RCLike.realRingEquiv h).toRingHom, fun z => ?_⟩
      change ‖((RCLike.realRingEquiv h z : ℝ) : ℂ)‖ = ‖z‖
      rw [Complex.norm_real]
      exact (RCLike.realLinearIsometryEquiv h).norm_map z
    · exact ⟨(RCLike.complexRingEquiv h).toRingHom, RCLike.norm_to_complex⟩
  obtain ⟨φ, hφ⟩ := hex
  have hi : Isometry φ := Isometry.of_dist_eq fun a b => by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, hφ]
  rw [← hφ (NormedSpace.exp x - 1), map_sub, map_one,
    NormedSpace.map_exp φ hi.continuous, ← Complex.exp_eq_exp_ℂ, ← hφ x]
  exact Complex.norm_exp_sub_one_le (by rw [hφ]; exact hx)

private theorem group_smooth_value {u Q X : ℝ} {r M m : ℕ} {a : Λ → ℝ}
    (hS : S.IsLocal T u) (hB : S.HasBounds T u r M Q X m a)
    (hu : 0 < u) (hM : 1 ≤ M) (hQ : 0 ≤ Q) (hX : 1 ≤ X)
    (P : Finset G) (E : Finset (EdgeOf G)) (V : Config G n) (hv : T.Short u E V)
    (hf : Summable (fiberWeight (tupleKey S T)
      (tupleBound S (selectionBound S T M m Q X a)) (P, E))) :
    ‖∑ o ∈ P, S.smoothOut T u o P E V‖ ≤
      corrMass S T (selectionBound S T M m Q X a) (P, E) := by
  let b := selectionBound S T M m Q X a
  let w := fiberWeight (tupleKey S T) (tupleBound S b) (P, E)
  have hw (c) : 0 ≤ w c := by
    unfold w fiberWeight
    split
    · exact tuple_nonneg S b (selection_nonneg S T M m Q X a hQ
        (zero_le_one.trans hX) hB.nonneg) _
    · exact le_rfl
  have hpoint (o : G) (c : Tuple (Finset Λ)) :
      ‖S.smoothSummand T (fun _ => True) o P E c V‖ ≤ S.tupleAnchor c o * w c := by
    have h := smooth_value_le S T hS hB hu hM hQ hX o P E V hv c
    by_cases hk : tupleKey S T c = (P, E)
    · have hk' : (S.tupleSupp c, S.tupleGraphOf T c) = (P, E) := hk
      simpa only [w, fiberWeight, ite_eq_left hk, ite_eq_left hk'] using h
    · have hk' : (S.tupleSupp c, S.tupleGraphOf T c) ≠ (P, E) := hk
      simpa only [w, fiberWeight, ite_eq_right hk, ite_eq_right hk'] using h
  have hanchor (o : G) (c : Tuple (Finset Λ)) : S.tupleAnchor c o ≤ 1 := by
    simpa using tuple_anchor_sum_le S T hS c {o}
  have hn o : Summable fun c => ‖S.smoothSummand T (fun _ => True) o P E c V‖ :=
    hf.of_nonneg_of_le (fun _ => norm_nonneg _) fun c =>
      (hpoint o c).trans (mul_le_of_le_one_left (hw c) (hanchor o c))
  have hdom f (hf' : f ∈ E) := (hv f hf').trans_lt (by linarith : u < 4 * u)
  have he o : S.smoothOut T u o P E V =
      -∑' c, S.smoothSummand T (fun _ => True) o P E c V := by
    rw [Selections.smoothOut, Selections.smoothPart, ite_eq_left hdom]
  calc
    _ ≤ ∑ o ∈ P, ‖S.smoothOut T u o P E V‖ := norm_sum_le _ _
    _ ≤ ∑ o ∈ P, ∑' c, ‖S.smoothSummand T (fun _ => True) o P E c V‖ := by
      apply sum_le_sum
      intro o _
      rw [he o, norm_neg]
      exact norm_tsum_le_tsum_norm (hn o)
    _ = ∑' c, ∑ o ∈ P, ‖S.smoothSummand T (fun _ => True) o P E c V‖ :=
      (Summable.tsum_finsetSum fun o _ => hn o).symm
    _ ≤ ∑' c, w c := by
      refine Summable.tsum_le_tsum (fun c => ?_) (summable_sum fun o _ => hn o) hf
      calc
        _ ≤ ∑ o ∈ P, S.tupleAnchor c o * w c := sum_le_sum fun o _ => hpoint o c
        _ = (∑ o ∈ P, S.tupleAnchor c o) * w c := (sum_mul ..).symm
        _ ≤ w c := mul_le_of_le_one_left (hw c) (tuple_anchor_sum_le S T hS c P)

private theorem corr_exp_value {u : ℝ} (k : Selections.CorrKey G) (V : Config G n)
    {d : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 1)
    (hv : T.Short u k.2 V → ‖∑ o ∈ k.1, S.smoothOut T u o k.1 k.2 V‖ ≤ d) :
    ‖S.corr T u k V‖ ≤ 2 * d := by
  unfold Selections.corr
  split
  · rename_i h
    exact (norm_exp_sub_one ((hv h).trans hd')).trans
      (mul_le_mul_of_nonneg_left (hv h) (by norm_num))
  · simp only [NormedSpace.exp_zero, sub_self, norm_zero]
    positivity

private theorem corr_empty {u : ℝ} (k : Selections.CorrKey G) (V : Config G n)
    (hk : ¬ k.1.Nonempty) : S.corr T u k V = 0 := by
  have he : k.1 = ∅ := not_nonempty_iff_eq_empty.mp hk
  simp only [Selections.corr, he, sum_empty, ite_self, NormedSpace.exp_zero, sub_self]

private theorem mass_site {M : ℕ} {s δ : ℝ} (b : Finset Λ → ℝ)
    (hb : ∀ C, 0 ≤ b C) (hs : 0 ≤ s)
    (hsite : SiteLe T M s S.tupleSupp (tupleBound S b) δ) :
    SiteLe T M s Prod.fst (corrMass S T b) δ := by
  exact site_group (supp := (Prod.fst : Selections.CorrKey G → Finset G))
    (tupleKey S T) (tupleBound S b) hs (tuple_nonneg S b hb) hsite

private theorem corr_value {u Q X s δ : ℝ} {r M m : ℕ} {a : Λ → ℝ}
    (hS : S.IsLocal T u) (hB : S.HasBounds T u r M Q X m a)
    (hu : 0 < u) (hM : 1 ≤ M) (hQ : 0 ≤ Q) (hX : 1 ≤ X)
    (hs : 0 ≤ s) (hδ : δ ≤ 1)
    (b : Finset Λ → ℝ) (hb : b = selectionBound S T M m Q X a)
    (hsite : SiteLe T M s S.tupleSupp (tupleBound S b) δ)
    (k : Selections.CorrKey G) (V : Config G n) :
    ‖S.corr T u k V‖ ≤ 2 * corrMass S T b k := by
  have hbn : ∀ C, 0 ≤ b C := by
    rw [hb]
    exact selection_nonneg S T M m Q X a hQ (zero_le_one.trans hX) hB.nonneg
  have hn := mass_nonneg S T b hbn k
  by_cases hk : k.1.Nonempty
  · have hm : SiteLe T M s Prod.fst (corrMass S T b) δ :=
      mass_site S T b hbn hs hsite
    have hsmall : corrMass S T b k ≤ 1 :=
      (site_point T hs (mass_nonneg S T b hbn) hm k hk).trans hδ
    apply corr_exp_value S T k V hn hsmall
    intro hv
    have hf : Summable (fiberWeight (tupleKey S T) (tupleBound S b) k) :=
      site_fiber (supp := Prod.fst) (tupleKey S T) (tupleBound S b) hs
        (tuple_nonneg S b hbn) hsite k hk
    rw [hb] at hf ⊢
    exact group_smooth_value S T hS hB hu hM hQ hX k.1 k.2 V hv hf
  · rw [corr_empty S T k V hk, norm_zero]
    exact mul_nonneg (by norm_num) hn

end Corrections


section Joins

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
variable (S : Selections 𝕜 n G Λ) (T : Periods G)

private theorem joined_items_nonempty {u : ℝ} (hS : S.IsLocal T u)
    {D : Finset (Selections.CorrKey G ⊕ Finset Λ)} (hD : S.IsJoined D) :
    ∀ x ∈ D, (S.joinSupp x).Nonempty := by
  intro x hx
  cases x with
  | inl k =>
    obtain ⟨C, _, hdis⟩ := hD.2.2.2 k (mem_toLeft.mpr hx)
    obtain ⟨y, hy, _⟩ := not_disjoint_iff.mp hdis
    exact ⟨y, hy⟩
  | inr C =>
    exact selection_support_nonempty S T hS (hD.2.2.1 C (mem_toRight.mpr hx)).1

private noncomputable def joinedBound (d : Selections.CorrKey G ⊕ Finset Λ → ℝ)
    (D : Finset (Selections.CorrKey G ⊕ Finset Λ)) : ℝ :=
  if S.IsJoined D then ∏ x ∈ D, d x else 0

omit [AddCommGroup G] in
private theorem joined_nonneg
    (d : Selections.CorrKey G ⊕ Finset Λ → ℝ) (hd : ∀ x, 0 ≤ d x) (D) :
    0 ≤ joinedBound S d D := by
  unfold joinedBound
  split
  · exact prod_nonneg fun x _ => hd x
  · exact le_rfl

private theorem joined_value {u : ℝ}
    (d : Selections.CorrKey G ⊕ Finset Λ → ℝ) (hd : ∀ x, 0 ≤ d x)
    (hcorr : ∀ k V, ‖S.corr T u k V‖ ≤ d (Sum.inl k))
    (hmem : ∀ C, S.IsMember C → ∀ V, ‖S.member T u C V‖ ≤ d (Sum.inr C))
    (P J D V) : ‖S.coverSummand T u P J D V‖ ≤ joinedBound S d D := by
  unfold Selections.coverSummand joinedBound
  split
  · rename_i h
    rw [ite_eq_left h.1, norm_prod]
    apply prod_le_prod₀ (fun _ _ => norm_nonneg _)
    intro x hx
    cases x with
    | inl k => exact hcorr k V
    | inr C => exact hmem C (h.1.2.2.1 C (mem_toRight.mpr hx)) V
  · rw [norm_zero]
    split
    · exact prod_nonneg fun x _ => hd x
    · exact le_rfl

private theorem joined_site {u s δ : ℝ} {M : ℕ}
    (hS : S.IsLocal T u) (d : Selections.CorrKey G ⊕ Finset Λ → ℝ)
    (hj : ∀ (y : G) (Y : Finset (Finset (Selections.CorrKey G ⊕ Finset Λ))),
      (∀ D ∈ Y, connected (fillSupport S.joinSupp) D ∧
        y ∈ supportUnion (fillSupport S.joinSupp) D) →
      ∑ D ∈ Y, Real.exp (s * T.load M (supportUnion (fillSupport S.joinSupp) D)) *
        (∑ x ∈ D, (T.load M (fillSupport S.joinSupp x) : ℝ)) ^ (0 : ℕ) *
        ∏ x ∈ D, (2 * d x) ≤ δ) :
    SiteLe T M s (supportUnion S.joinSupp) (fun D => 2 ^ D.card * joinedBound S d D) δ := by
  intro y Y hy
  let Z := Y.filter S.IsJoined
  calc
    _ = ∑ D ∈ Z, Real.exp (s * T.load M (supportUnion (fillSupport S.joinSupp) D)) *
        (∑ x ∈ D, (T.load M (fillSupport S.joinSupp x) : ℝ)) ^ (0 : ℕ) *
        ∏ x ∈ D, (2 * d x) := by
      rw [sum_filter]
      apply sum_congr rfl
      intro D _
      by_cases hD : S.IsJoined D
      · simp only [joinedBound, hD, ite_true,
          fill_union S.joinSupp D (joined_items_nonempty S T hS hD),
          pow_zero, mul_one, prod_mul_distrib, prod_const]
      · simp [joinedBound, hD]
    _ ≤ δ := hj y Z fun D hD => by
      obtain ⟨hDY, hD'⟩ := mem_filter.mp hD
      have hn := joined_items_nonempty S T hS hD'
      rw [fill_union S.joinSupp D hn]
      exact ⟨fill_connected _ D hn hD'.1, hy D hDY⟩

private theorem joined_summable {u s δ : ℝ} {M : ℕ}
    (hS : S.IsLocal T u) (hs : 0 ≤ s)
    (d : Selections.CorrKey G ⊕ Finset Λ → ℝ) (hd : ∀ x, 0 ≤ d x)
    (hvalue : ∀ P J D V, ‖S.coverSummand T u P J D V‖ ≤ joinedBound S d D)
    (hsite : SiteLe T M s (supportUnion S.joinSupp)
      (fun D => 2 ^ D.card * joinedBound S d D) δ)
    (P : Finset G) (J : Finset (EdgeOf G)) (V : Config G n) :
    Summable fun D => ‖S.coverSummand T u P J D V‖ := by
  by_cases hP : P.Nonempty
  · have hsite' : SiteLe T M s (supportUnion S.joinSupp) (joinedBound S d) δ := by
      apply hsite.mono le_rfl _ (fun D => mul_nonneg (by positivity) (joined_nonneg S d hd D))
        le_rfl
      intro D
      exact le_mul_of_one_le_left (joined_nonneg S d hd D) (one_le_pow₀ (by norm_num))
    have hf : Summable (fiberWeight (supportUnion S.joinSupp) (joinedBound S d) P) :=
      site_fiber (supp := id) (supportUnion S.joinSupp) (joinedBound S d) hs
        (joined_nonneg S d hd) hsite' P hP
    refine hf.of_nonneg_of_le (fun _ => norm_nonneg _) fun D => ?_
    unfold fiberWeight
    by_cases h : supportUnion S.joinSupp D = P
    · rw [ite_eq_left h]
      exact hvalue P J D V
    · simp [Selections.coverSummand, h]
  · have hz (D : Finset (Selections.CorrKey G ⊕ Finset Λ)) :
        S.coverSummand T u P J D V = 0 := by
      unfold Selections.coverSummand
      apply ite_eq_right
      intro h
      exact hP (h.2.1 ▸ nonempty_union h.1.1 (joined_items_nonempty S T hS h.1))
    simp [hz]

private theorem mixed_site {M : ℕ} {s δ₁ δ₂ : ℝ}
    (b : Finset Λ → ℝ) (v : Selections.CorrKey G → ℝ)
    (hsel : SiteLe T M s S.support b δ₁) (hcorr : SiteLe T M s Prod.fst v δ₂) :
    SiteLe T M s S.joinSupp (fun x => 2 * Sum.elim (fun k => 2 * v k) b x)
      (2 * (2 * δ₂ + δ₁)) := by
  intro y Y hy
  rw [sum_sum_eq_sum_toLeft_add_sum_toRight]
  have hl : ∑ k ∈ Y.toLeft, Real.exp (s * T.load M k.1) * v k ≤ δ₂ :=
    hcorr y _ fun k hk => hy (Sum.inl k) (mem_toLeft.mp hk)
  have hr : ∑ C ∈ Y.toRight, Real.exp (s * T.load M (S.support C)) * b C ≤ δ₁ :=
    hsel y _ fun C hC => hy (Sum.inr C) (mem_toRight.mp hC)
  change (∑ k ∈ Y.toLeft, Real.exp (s * T.load M k.1) * (2 * (2 * v k))) +
    (∑ C ∈ Y.toRight, Real.exp (s * T.load M (S.support C)) * (2 * b C)) ≤ _
  calc
    _ = 4 * (∑ k ∈ Y.toLeft, Real.exp (s * T.load M k.1) * v k) +
        2 * (∑ C ∈ Y.toRight, Real.exp (s * T.load M (S.support C)) * b C) := by
      rw [mul_sum, mul_sum]
      congr 1
      all_goals apply sum_congr rfl; intro x _; ring
    _ ≤ _ := by linarith

private theorem mass_empty {u : ℝ} (hS : S.IsLocal T u)
    (b : Finset Λ → ℝ) (k : Selections.CorrKey G) (hk : ¬ k.1.Nonempty) :
    corrMass S T b k = 0 := by
  unfold corrMass
  have hz (c : Tuple (Finset Λ)) :
      fiberWeight (tupleKey S T) (tupleBound S b) k c = 0 := by
    unfold fiberWeight
    split
    · rename_i h
      unfold tupleBound
      apply ite_eq_right
      intro hc
      exact hk (congrArg Prod.fst h ▸ tuple_support_nonempty S T hS hc)
    · rfl
  simp [hz]

end Joins


private theorem smallness_bounds (K₁ K₂ K₃ M Q X ε : ℝ) (m : ℕ)
    (h₁ : 1 ≤ K₁) (h₂ : 1 ≤ K₂) (h₃ : 1 ≤ K₃)
    (hM : 1 ≤ M) (hMX : M ≤ X) (hQ : 1 ≤ Q) (hε : 0 ≤ ε) :
    let δ₁ := K₁ * 2 ^ m * Q * X ^ m * ε
    let δ₂ := K₂ * δ₁
    let δ₃ := 2 * (2 * δ₂ + δ₁)
    let B := (6 * K₃ * K₂ * K₁ * 2 ^ m) * Q * X ^ (m + 2) * ε
    B ≤ 1 →
      K₁ * M ^ 2 * ε ≤ 1 ∧ K₂ * M ^ 2 * δ₁ ≤ 1 ∧ δ₂ ≤ 1 ∧
      K₃ * M ^ 2 * δ₃ ≤ 1 ∧ K₃ * δ₃ ≤ B := by
  intro δ₁ δ₂ δ₃ B hB
  have hX := hM.trans hMX
  have hn₁ : 0 ≤ δ₁ := by dsimp [δ₁]; positivity
  have hn₂ : 0 ≤ δ₂ := by dsimp [δ₂]; positivity
  have hn₃ : 0 ≤ δ₃ := by dsimp [δ₃]; positivity
  have h12 : δ₁ ≤ δ₂ := le_mul_of_one_le_left hn₁ h₂
  have h23 : δ₂ ≤ δ₃ := by dsimp [δ₃]; linarith
  have h3b : δ₃ ≤ 6 * δ₂ := by dsimp [δ₃]; linarith
  have hM2 : 1 ≤ M ^ 2 := one_le_pow₀ hM
  have hlarge : K₃ * M ^ 2 * δ₃ ≤ B := calc
    _ ≤ K₃ * M ^ 2 * (6 * δ₂) :=
      mul_le_mul_of_nonneg_left h3b (by positivity)
    _ ≤ K₃ * X ^ 2 * (6 * δ₂) := by
      gcongr
    _ = B := by
      dsimp [B, δ₂, δ₁]
      rw [pow_add]
      ring
  have h3 : K₃ * δ₃ ≤ K₃ * M ^ 2 * δ₃ := calc
    _ ≤ M ^ 2 * (K₃ * δ₃) := le_mul_of_one_le_left (by positivity) hM2
    _ = _ := by ring
  have h2' : M ^ 2 * δ₂ ≤ K₃ * M ^ 2 * δ₃ := by
    calc
      _ ≤ M ^ 2 * δ₃ := mul_le_mul_of_nonneg_left h23 (sq_nonneg M)
      _ ≤ _ := by
        rw [mul_assoc]
        exact le_mul_of_one_le_left (by positivity) h₃
  have h2 : K₂ * M ^ 2 * δ₁ ≤ 1 := calc
    _ = M ^ 2 * δ₂ := by dsimp [δ₂]; ring
    _ ≤ 1 := h2'.trans (hlarge.trans hB)
  have hf : 1 ≤ 2 ^ m * Q * X ^ m :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hQ) (one_le_pow₀ hX)
  have h1 : K₁ * ε ≤ δ₁ := by
    dsimp [δ₁]
    calc
      _ ≤ (2 ^ m * Q * X ^ m) * (K₁ * ε) :=
        le_mul_of_one_le_left (by positivity) hf
      _ = _ := by ring
  have h1' : K₁ * M ^ 2 * ε ≤ M ^ 2 * δ₂ := calc
    _ = M ^ 2 * (K₁ * ε) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (h1.trans h12) (sq_nonneg M)
  exact ⟨h1'.trans (h2'.trans (hlarge.trans hB)), h2,
    (le_mul_of_one_le_left hn₂ hM2).trans (h2'.trans (hlarge.trans hB)),
    hlarge.trans hB, h3.trans hlarge⟩


end ExpLogJoin


open ExpLogJoin

/-- Absolute signed cover bounds, including the factor two per joined item (L1729-L1739). -/
theorem LogJoinBounds.proof : LogJoinBounds.Stmt := by
  intro s hs
  obtain ⟨sj, hsj, hjoin⟩ := JoinSets.proof s hs
  obtain ⟨st, hst, htuple⟩ := JoinTuples.proof sj (hs.trans hsj)
  obtain ⟨s₁, hs₁, hselect⟩ := JoinSets.proof st (hs.trans (hsj.trans hst))
  refine ⟨s₁, hsj.trans (hst.trans hs₁), ?_⟩
  intro r m
  obtain ⟨K₁, hK₁, hset₁⟩ := hselect m
  obtain ⟨K₂, hK₂, htup⟩ := htuple 0
  obtain ⟨K₃, hK₃, hset₃⟩ := hjoin 0
  let C := 6 * K₃ * K₂ * K₁ * (2 : ℝ) ^ m
  have hC : 1 ≤ C :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le (by norm_num) hK₃) hK₂) hK₁)
      (one_le_pow₀ (by norm_num))
  refine ⟨C, m + 2, hC, ?_⟩
  intro 𝕜 _ n G Λ _ _ S T u M Q X ε a t hS hu hM hMX hQ hB ht hsite hε hsmall
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hX : 1 ≤ X := hM'.trans hMX
  have hQ' : 0 ≤ Q := zero_le_one.trans hQ
  have hX' : 0 ≤ X := zero_le_one.trans hX
  let δ₁ := K₁ * 2 ^ m * Q * X ^ m * ε
  let δ₂ := K₂ * δ₁
  let δ₃ := 2 * (2 * δ₂ + δ₁)
  obtain ⟨hsmall₁, hsmall₂, hsmallcorr, hsmall₃, hbudget⟩ :=
    smallness_bounds K₁ K₂ K₃ (M : ℝ) Q X ε m hK₁ hK₂ hK₃ hM' hMX hQ hε hsmall
  have haSite : SiteLe T M s₁ S.supp a ε :=
    hsite.mono le_rfl (fun l => le_mul_of_one_le_left (hB.nonneg l) (ht l))
      (fun l => mul_nonneg (zero_le_one.trans (ht l)) (hB.nonneg l)) le_rfl
  let b := selectionBound S T M m Q X a
  have hb : ∀ D, 0 ≤ b D := selection_nonneg S T M m Q X a hQ' hX' hB.nonneg
  have hbempty (D : Finset Λ) (hD : ¬ (S.support D).Nonempty) : b D = 0 := by
    unfold b selectionBound
    exact ite_eq_right (fun hc => hD (selection_support_nonempty S T hS hc))
  have hselSite : SiteLe T M st S.support b δ₁ := by
    exact selection_site S T M m Q X a
      (hset₁ G Λ T M S.supp a ε hM hS.supp_nonempty hB.nonneg haSite hsmall₁) hQ' hX'
  have hfill : SiteLe T M st (fillSupport S.support) b δ₁ :=
    fill_site hselSite hbempty
  have htupleSite : SiteLe T M sj S.tupleSupp (tupleBound S b) δ₂ := by
    exact tuple_site S T hS b
      (htup G (Finset Λ) T M (fillSupport S.support) b δ₁ hM
        (fill_nonempty S.support) hb hfill hsmall₂)
  let v := corrMass S T b
  have hv : ∀ k, 0 ≤ v k := mass_nonneg S T b hb
  have hmassSite : SiteLe T M sj Prod.fst v δ₂ :=
    mass_site S T b hb (hs.trans hsj) htupleSite
  have hcorr (k : Selections.CorrKey G) (V : Config G n) : ‖S.corr T u k V‖ ≤ 2 * v k :=
    corr_value S T hS hB hu hM hQ' hX (hs.trans hsj) hsmallcorr b rfl htupleSite k V
  have hmem (D : Finset Λ) (hD : S.IsMember D) (V : Config G n) :
      ‖S.member T u D V‖ ≤ b D := by
    unfold Selections.member
    split
    · rename_i hv'
      exact (hB.value D hD V hv').trans
        (selection_value_le S T M m Q X a hM hQ' hX hB.nonneg hD.1)
    · rw [norm_zero]
      exact hb D
  let d : Selections.CorrKey G ⊕ Finset Λ → ℝ := Sum.elim (fun k => 2 * v k) b
  have hd : ∀ x, 0 ≤ d x := by
    intro x
    cases x with
    | inl k => exact mul_nonneg (by norm_num) (hv k)
    | inr D => exact hb D
  have hzero (x) (hx : ¬ (S.joinSupp x).Nonempty) : 2 * d x = 0 := by
    cases x with
    | inl k =>
      have he : v k = 0 := mass_empty S T hS b k hx
      change 2 * (2 * v k) = 0
      rw [he, mul_zero, mul_zero]
    | inr D =>
      change 2 * b D = 0
      rw [hbempty D hx, mul_zero]
  have hselSite' : SiteLe T M sj S.support b δ₁ :=
    hselSite.mono hst (fun _ => le_rfl) hb le_rfl
  have hmix : SiteLe T M sj S.joinSupp (fun x => 2 * d x) δ₃ :=
    mixed_site S T b v hselSite' hmassSite
  have hfill' : SiteLe T M sj (fillSupport S.joinSupp) (fun x => 2 * d x) δ₃ :=
    fill_site hmix hzero
  have hjoined : SiteLe T M s (supportUnion S.joinSupp)
      (fun D => 2 ^ D.card * joinedBound S d D) (K₃ * δ₃) :=
    joined_site S T hS d
      (hset₃ G _ T M (fillSupport S.joinSupp) (fun x => 2 * d x) δ₃ hM
        (fill_nonempty S.joinSupp) (fun x => mul_nonneg (by norm_num) (hd x))
        hfill' hsmall₃)
  have hvalue := joined_value S T d hd hcorr hmem
  refine ⟨joinedBound S d, joined_nonneg S d hd, hvalue, ?_, ?_⟩
  · exact hjoined.mono le_rfl (fun _ => le_rfl)
      (fun D => mul_nonneg (by positivity) (joined_nonneg S d hd D)) hbudget
  · exact joined_summable S T hS hs d hd hvalue hjoined

end SigmaModel
