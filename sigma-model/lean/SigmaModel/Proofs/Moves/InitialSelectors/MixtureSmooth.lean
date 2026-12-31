module

public import SigmaModel.Proofs.Moves.InitialSelectors.Mixture
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Jet bounds of selection weights which do not depend on the volume (P2:L1760)

`smoothBound` asks for bounds of the derivatives of the normalised extension on unit spins. The
weights of Section 4 are products of scalar cutoffs of sums of local functions. The lemmas here
give bounds which depend only on the local function, the number of terms and the cutoffs, not on
the set of sites.
-/

public section

open MeasureTheory SigmaModel.Compact Set

namespace SigmaModel.MovesMixture

variable {X : Type*} [Fintype X] {n : ℕ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A fixed smooth function of parameters and of a contraction of the spins has jets bounded
independently of the set of sites. -/
theorem smoothBound_of_local {P W : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {φ : P × W → E} {V : Set (P × W)}
    (hV : IsOpen V) (hφ : ContDiffOn ℝ (⊤ : ℕ∞) φ V) {K : Set (P × W)} (hK : IsCompact K)
    (hKV : K ⊆ V) (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (X : Type*) [Fintype X] (n : ℕ)
      (L : (X → Amb n) →L[ℝ] W), ‖L‖ ≤ 1 → ∀ (p : P) (f : Config X n → E),
      (∀ q : Config X n, (p, L fun x => q x) ∈ K) →
      (∀ v ∈ ambientChart (Set.univ : Set (Config X n)),
        (p, L v) ∈ V ∧ normalizedExtension f v = φ (p, L v)) → smoothBound f m C := by
  have hb : ∀ k : ℕ, ∃ C : ℝ, ∀ z ∈ K, ‖iteratedFDerivWithin ℝ k φ V z‖ ≤ C := by
    intro k
    have h := hφ.continuousOn_iteratedFDerivWithin (m := k) (by exact_mod_cast le_top)
      hV.uniqueDiffOn
    exact hK.exists_bound_of_continuousOn (h.mono hKV)
  choose C hC using hb
  refine ⟨∑ k ∈ Finset.range (m + 1), |C k|, Finset.sum_nonneg fun _ _ => abs_nonneg _,
    fun X _ n L hL p f hq hf => ?_⟩
  let V' : Set (P × W) := (fun w => (p, (0 : W)) + w) ⁻¹' V
  have hV' : IsOpen V' := hV.preimage (by fun_prop)
  let h : P × W → E := fun w => φ ((p, 0) + w)
  have hh : ContDiffOn ℝ (⊤ : ℕ∞) h V' :=
    hφ.comp (contDiffOn_const.add contDiffOn_id) fun w hw => hw
  let M : (X → Amb n) →L[ℝ] P × W := (ContinuousLinearMap.inr ℝ P W).comp L
  have hMv : ∀ v, (p, (0 : W)) + M v = (p, L v) := fun v => by
    change ((p, (0 : W)) + ((0 : P), L v)) = (p, L v)
    simp
  have hM : ‖M‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
    have h1 : ‖M v‖ = ‖L v‖ := by
      change ‖((0 : P), L v)‖ = ‖L v‖
      simp [Prod.norm_def]
    rw [h1, one_mul]
    exact (L.le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg _) hL)
  have hchart : ∀ v ∈ ambientChart (Set.univ : Set (Config X n)), M v ∈ V' := by
    intro v hv
    change (p, (0 : W)) + M v ∈ V
    rw [hMv]
    exact (hf v hv).1
  have he : EqOn (normalizedExtension f) (h ∘ M) (ambientChart Set.univ) := by
    intro v hv
    rw [(hf v hv).2]
    change φ (p, L v) = φ ((p, 0) + M v)
    rw [hMv]
  have hMV : IsOpen (M ⁻¹' V') := hV'.preimage M.continuous
  refine ⟨((hh.comp M.contDiff.contDiffOn (mapsTo_preimage _ _)).mono hchart).congr he,
    fun q k hk => ?_⟩
  have hv := coe_mem_ambientChart q
  have hev : normalizedExtension f =ᶠ[nhds (fun x => (q x : Amb n))] (h ∘ M) :=
    Filter.eventually_of_mem (isOpen_ambientChart_univ'.mem_nhds hv) he
  rw [(hev.iteratedFDeriv ℝ k).eq_of_nhds,
    ← iteratedFDerivWithin_of_isOpen k hMV (hchart _ hv),
    M.iteratedFDerivWithin_comp_right hh hV'.uniqueDiffOn hMV.uniqueDiffOn (hchart _ hv)
      (by exact_mod_cast le_top)]
  have hw : ‖iteratedFDerivWithin ℝ k h V' (M fun x => (q x : Amb n))‖ ≤ |C k| := by
    rw [iteratedFDerivWithin_of_isOpen k hV' (hchart _ hv)]
    have h2 : iteratedFDeriv ℝ k h (M fun x => (q x : Amb n)) =
        iteratedFDeriv ℝ k φ (p, L fun x => (q x : Amb n)) := by
      rw [← hMv]
      exact iteratedFDeriv_comp_add_left k _ _
    rw [h2, ← iteratedFDerivWithin_of_isOpen k hV (hKV (hq q))]
    exact (hC k _ (hq q)).trans (le_abs_self _)
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans (hw.trans
    (Finset.single_le_sum (f := fun k => |C k|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.mpr (by omega))))
  rw [Finset.prod_const]
  exact pow_le_one₀ (norm_nonneg _) hM

theorem normalizedExtension_finsum {F : Type*} [AddCommMonoid F] {ι : Type*} (S : Finset ι)
    (f : ι → Config X n → F) (v : X → Amb n) :
    normalizedExtension (fun q => ∑ i ∈ S, f i q) v = ∑ i ∈ S, normalizedExtension (f i) v := by
  unfold normalizedExtension
  split_ifs
  · rfl
  · simp

theorem smoothBound_sum {ι : Type*} (S : Finset ι) {f : ι → Config X n → E} {m : ℕ}
    {C : ι → ℝ} (h : ∀ i ∈ S, smoothBound (f i) m (C i)) :
    smoothBound (fun q => ∑ i ∈ S, f i q) m (∑ i ∈ S, C i) := by
  have he : normalizedExtension (fun q => ∑ i ∈ S, f i q) =
      ∑ i ∈ S, normalizedExtension (f i) := by
    funext v
    rw [normalizedExtension_finsum, Finset.sum_apply]
  have hs : IsOpen (ambientChart (Set.univ : Set (Config X n))) := isOpen_ambientChart_univ'
  constructor
  · rw [he]
    have h1 := ContDiffOn.sum (𝕜 := ℝ) (n := (⊤ : ℕ∞)) (s := S)
      (t := ambientChart (Set.univ : Set (Config X n)))
      (f := fun i => normalizedExtension (f i)) fun i hi => (h i hi).1
    exact h1.congr fun v _ => by rw [Finset.sum_apply]
  · intro q k hk
    have hv := coe_mem_ambientChart q
    rw [he, ← iteratedFDerivWithin_of_isOpen k hs hv,
      iteratedFDerivWithin_sum_apply hs.uniqueDiffOn hv fun i hi =>
        ((h i hi).1.contDiffWithinAt hv).of_le (by exact_mod_cast le_top)]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    rw [iteratedFDerivWithin_of_isOpen k hs hv]
    exact (h i hi).2 q k hk

theorem smoothBound_mul {f g : Config X n → ℝ} {m : ℕ} {C D : ℝ} (hf : smoothBound f m C)
    (hg : smoothBound g m D) (hC : 0 ≤ C) (hD : 0 ≤ D) :
    smoothBound (fun q => f q * g q) m (2 ^ m * C * D) := by
  have he : normalizedExtension (fun q => f q * g q) =
      fun v => normalizedExtension f v * normalizedExtension g v := by
    funext v
    unfold normalizedExtension
    split_ifs
    · rfl
    · simp
  have hs : IsOpen (ambientChart (Set.univ : Set (Config X n))) := isOpen_ambientChart_univ'
  refine ⟨he ▸ hf.1.mul hg.1, fun q k hk => ?_⟩
  have hv := coe_mem_ambientChart q
  rw [he, ← iteratedFDerivWithin_of_isOpen k hs hv]
  refine (norm_iteratedFDerivWithin_mul_le hf.1 hg.1 hs.uniqueDiffOn hv
    (by exact_mod_cast le_top)).trans ?_
  have h1 : ∀ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
      ‖iteratedFDerivWithin ℝ i (normalizedExtension f) (ambientChart Set.univ)
        fun x => (q x : Amb n)‖ *
      ‖iteratedFDerivWithin ℝ (k - i) (normalizedExtension g) (ambientChart Set.univ)
        fun x => (q x : Amb n)‖ ≤ (k.choose i : ℝ) * (C * D) := by
    intro i hi
    have hik : i ≤ k := by
      have := Finset.mem_range.mp hi
      omega
    rw [iteratedFDerivWithin_of_isOpen i hs hv, iteratedFDerivWithin_of_isOpen (k - i) hs hv,
      mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (hf.2 q i (by omega))
      (hg.2 q (k - i) (by omega)) (norm_nonneg _) hC) (Nat.cast_nonneg _)
  refine (Finset.sum_le_sum h1).trans ?_
  have h2 : ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) = 2 ^ k := by
    exact_mod_cast Nat.sum_range_choose k
  rw [← Finset.sum_mul, h2, mul_assoc]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hk) (mul_nonneg hC hD)

/-- A scalar function with jets of order `i` at most `M lⁱ`, after a function with bounded
jets. -/
theorem smoothBound_comp {f : Config X n → ℝ} {g : ℝ → ℝ} {m : ℕ} {M l D : ℝ}
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hgb : ∀ i ≤ m, ∀ x, ‖iteratedFDeriv ℝ i g x‖ ≤ M * l ^ i)
    (hf : smoothBound f m D) (hl : 1 ≤ l) (hD : 1 ≤ D) :
    smoothBound (fun q => g (f q)) m (m.factorial * M * (l * D) ^ m) := by
  have hs : IsOpen (ambientChart (Set.univ : Set (Config X n))) := isOpen_ambientChart_univ'
  have he : EqOn (normalizedExtension fun q => g (f q)) (g ∘ normalizedExtension f)
      (ambientChart Set.univ) := by
    intro v hv
    obtain ⟨h, -⟩ := hv
    simp [normalizedExtension, dite_eq_left h]
  have hM : 0 ≤ M := by
    have h := (norm_nonneg _).trans (hgb 0 (Nat.zero_le _) 0)
    simpa using h
  refine ⟨(hg.comp_contDiffOn hf.1).congr he, fun q k hk => ?_⟩
  have hv := coe_mem_ambientChart q
  have hev : (normalizedExtension fun q => g (f q))
      =ᶠ[nhds (fun x => (q x : Amb n))] (g ∘ normalizedExtension f) :=
    Filter.eventually_of_mem (hs.mem_nhds hv) he
  rw [(hev.iteratedFDeriv ℝ k).eq_of_nhds, ← iteratedFDerivWithin_of_isOpen k hs hv]
  have h := norm_iteratedFDerivWithin_comp_le (𝕜 := ℝ) (g := g) (f := normalizedExtension f)
    (n := k) (N := (⊤ : ℕ∞)) (t := Set.univ) (C := M * l ^ m) (D := D) hg.contDiffOn hf.1
    (by exact_mod_cast le_top) uniqueDiffOn_univ hs.uniqueDiffOn (mapsTo_univ _ _) hv
    (fun i hi => by
      rw [iteratedFDerivWithin_univ]
      exact (hgb i (hi.trans hk) _).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl (hi.trans hk)) hM))
    (fun i hi1 hi => by
      rw [iteratedFDerivWithin_of_isOpen i hs hv]
      exact (hf.2 q i (hi.trans hk)).trans (le_self_pow₀ hD (by omega)))
  refine h.trans ?_
  have h1 : (k.factorial : ℝ) ≤ m.factorial := by exact_mod_cast Nat.factorial_le hk
  have h2 : D ^ k ≤ D ^ m := pow_le_pow_right₀ hD hk
  have h3 : 0 ≤ l ^ m := pow_nonneg (by linarith) _
  calc (k.factorial : ℝ) * (M * l ^ m) * D ^ k ≤ m.factorial * (M * l ^ m) * D ^ m := by
        have h4 : 0 ≤ D ^ k := pow_nonneg (by linarith) _
        gcongr
    _ = m.factorial * M * (l * D) ^ m := by rw [mul_pow]; ring

/-! ### Smooth steps -/

/-- The jets of the smooth transition of an affine function. -/
theorem exists_bound_transition (m : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ i ≤ m, ∀ a c x : ℝ,
      ‖iteratedFDeriv ℝ i (fun y => Real.smoothTransition (a * y + c)) x‖ ≤ M * |a| ^ i := by
  have hs : ∀ i : ℕ, ContDiff ℝ i Real.smoothTransition := fun i =>
    Real.smoothTransition.contDiff
  have hb : ∀ i : ℕ, ∃ M : ℝ, ∀ x, ‖iteratedDeriv i Real.smoothTransition x‖ ≤ M := by
    intro i
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · refine ⟨1, fun x => ?_⟩
      rw [iteratedDeriv_zero, Real.norm_eq_abs,
        abs_of_nonneg (Real.smoothTransition.nonneg x)]
      exact Real.smoothTransition.le_one x
    · have hc : Continuous (iteratedDeriv i Real.smoothTransition) :=
        (hs i).continuous_iteratedDeriv i le_rfl
      obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
        hc.continuousOn
      refine ⟨max M 0, fun x => ?_⟩
      by_cases hx : x ∈ Icc (0 : ℝ) 1
      · exact (hM x hx).trans (le_max_left _ _)
      · have hz : iteratedDeriv i Real.smoothTransition x = 0 := by
          have hconst : ∀ (a : ℝ) (U : Set ℝ), IsOpen U → x ∈ U →
              EqOn Real.smoothTransition (fun _ => a) U →
              iteratedDeriv i Real.smoothTransition x = 0 := by
            intro a U hU hxU he
            have hev : Real.smoothTransition =ᶠ[nhds x] fun _ => a :=
              Filter.eventually_of_mem (hU.mem_nhds hxU) he
            rw [(hev.iteratedDeriv i).eq_of_nhds, iteratedDeriv_const]
            simp [hi.ne']
          rcases not_and_or.mp hx with h | h
          · exact hconst 0 (Iio 0) isOpen_Iio (not_le.mp h) fun y hy =>
              Real.smoothTransition.zero_of_nonpos (le_of_lt hy)
          · exact hconst 1 (Ioi 1) isOpen_Ioi (not_le.mp h) fun y hy =>
              Real.smoothTransition.one_of_one_le (le_of_lt hy)
        rw [hz, norm_zero]
        exact le_max_right _ _
  choose M hM using hb
  refine ⟨∑ i ∈ Finset.range (m + 1), |M i|, Finset.sum_nonneg fun _ _ => abs_nonneg _,
    fun i hi a c x => ?_⟩
  have h1 : ContDiff ℝ i fun y => Real.smoothTransition (y + c) :=
    (hs i).comp (contDiff_id.add contDiff_const)
  have h2 : iteratedDeriv i (fun y => Real.smoothTransition (a * y + c)) x =
      a ^ i * iteratedDeriv i Real.smoothTransition (a * x + c) := by
    have h3 := congrFun (iteratedDeriv_comp_const_mul h1 a) x
    simp only [iteratedDeriv_comp_add_const] at h3
    exact h3
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, h2, norm_mul, norm_pow, Real.norm_eq_abs,
    mul_comm]
  refine mul_le_mul_of_nonneg_right ((hM i _).trans ((le_abs_self _).trans
    (Finset.single_le_sum (f := fun i => |M i|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.mpr (by omega))))) (pow_nonneg (abs_nonneg _) _)

/-- A smooth cutoff of `f`, with transition `a y + c`, has jets of order `m` of size `|a|ᵐ`. -/
theorem exists_smoothBound_transition (m : ℕ) {D : ℝ} (hD : 1 ≤ D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (X : Type*) [Fintype X] (n : ℕ) (f : Config X n → ℝ),
      smoothBound f m D → ∀ a c l : ℝ, 1 ≤ l → |a| ≤ l →
      smoothBound (fun q => Real.smoothTransition (a * f q + c)) m (C * l ^ m) := by
  obtain ⟨M, hM, hb⟩ := exists_bound_transition m
  refine ⟨m.factorial * M * D ^ m, by positivity, fun X _ n f hf a c l hl ha => ?_⟩
  have h := smoothBound_comp (g := fun y => Real.smoothTransition (a * y + c)) (M := M) (l := l)
    (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).add contDiff_const))
    (fun i hi x => (hb i hi a c x).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg _) ha _) hM)) hf hl hD
  exact smoothBound_of_le h (le_of_eq (by rw [mul_pow]; ring))

end SigmaModel.MovesMixture
