module

public import SigmaModel.Proofs.Exp.IntegralBase.Cutoffs
public import SigmaModel.Proofs.Exp.IntegralBase.ProductJets
public import SigmaModel.Proofs.Exp.IntegralBase.Directions
public import SigmaModel.Proofs.Exp.IntegralBase.Powers

/-! Fixed-spin factor jets for SelectionIntegralBase, L1660–L1668. -/

public section

namespace SigmaModel.IntegralBase

open Filter Set
open scoped Matrix

theorem complement_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x : E} {r : ℕ} {D : ℝ} (hf : ContDiffAt ℝ r f x)
    (h01 : 0 ≤ f x ∧ f x ≤ 1)
    (hD : ∀ k ≤ r, ‖iteratedFDeriv ℝ k f x‖ ≤ D ^ k) :
    ContDiffAt ℝ r (fun z => f z - 1) x ∧
      ∀ k ≤ r, ‖iteratedFDeriv ℝ k (fun z => f z - 1) x‖ ≤ D ^ k := by
  refine ⟨hf.sub contDiffAt_const, fun k hk => ?_⟩
  by_cases hk0 : k = 0
  · subst k
    rw [norm_iteratedFDeriv_zero, pow_zero, Real.norm_eq_abs, abs_of_nonpos (by linarith [h01.2])]
    linarith [h01.1]
  · rw [show (fun z => f z - 1) = f - fun _ => 1 from rfl,
      iteratedFDeriv_sub_apply (hf.of_le (by exact_mod_cast hk)) contDiffAt_const,
      iteratedFDeriv_const_of_ne hk0, Pi.zero_apply, sub_zero]
    exact hD k hk

theorem cast_deriv {𝕜 E : Type} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x : E} {r : ℕ} (hf : ContDiffAt ℝ r f x) :
    ContDiffAt ℝ r (fun z => (f z : 𝕜)) x ∧
      ∀ k ≤ r, ‖iteratedFDeriv ℝ k (fun z => (f z : 𝕜)) x‖ =
        ‖iteratedFDeriv ℝ k f x‖ := by
  let L : ℝ →ₗᵢ[ℝ] 𝕜 := RCLike.ofRealLI
  refine ⟨L.toContinuousLinearMap.contDiff.contDiffAt.comp x hf, fun k hk => ?_⟩
  change ‖iteratedFDeriv ℝ k (L.toContinuousLinearMap ∘ f) x‖ = _
  rw [L.toContinuousLinearMap.iteratedFDeriv_comp_left hf (by exact_mod_cast hk),
    L.norm_compContinuousMultilinearMap]

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
  (X : StepOn 𝕜 n G G') (s : StepState n G G')

/-- Uniform cutoff bounds in a regular step. The constant only depends on n, W and Kc. -/
structure CutoffJets (D : ℝ) : Prop where
  one_le : 1 ≤ D
  cutA : ∀ {j : ℕ} (A : Fin j → G' → Skew n) (x : G),
    let f := fun z => X.cutA (X.turnSq (rotateSpins A z s.V) s.q x)
    ContDiff ℝ (⊤ : ℕ∞) f ∧ (∀ z, 0 ≤ f z ∧ f z ≤ 1) ∧
      ((∀ i y v, ‖Matrix.toEuclideanLin (A i y : Matrix (Fin n) (Fin n) ℝ) v‖ ≤
        X.u' * ‖v‖) →
      ∀ k ≤ 8, ‖iteratedFDeriv ℝ k f 0‖ ≤ (D * (j + 1)) ^ k)
  cutB : ∀ {j : ℕ} (A : Fin j → G' → Skew n) (x : G),
    let f := fun z => X.cutB (X.turnSq (rotateSpins A z s.V) s.q x)
    ContDiff ℝ (⊤ : ℕ∞) f ∧ (∀ z, 0 ≤ f z ∧ f z ≤ 1) ∧
      ((∀ i y v, ‖Matrix.toEuclideanLin (A i y : Matrix (Fin n) (Fin n) ℝ) v‖ ≤
        X.u' * ‖v‖) →
      ∀ k ≤ 8, ‖iteratedFDeriv ℝ k f 0‖ ≤ (D * (j + 1)) ^ k)
  profile : ∀ {j : ℕ} (A : Fin j → G' → Skew n) (a : EdgeOf G ⊕ G'),
    let f := fun z => X.profile s.q (rotateSpins A z s.V) (X.chosen (fun _ => none) s.q) a
    ContDiff ℝ (⊤ : ℕ∞) f ∧ (∀ z, 0 ≤ f z ∧ f z ≤ 1) ∧
      ((∀ i y v, ‖Matrix.toEuclideanLin (A i y : Matrix (Fin n) (Fin n) ℝ) v‖ ≤
        X.u' * ‖v‖) →
      ∀ k ≤ 8, ‖iteratedFDeriv ℝ k f 0‖ ≤ (D * (j + 1)) ^ k)

private theorem smooth_rotation {G : Type} {n j : ℕ} (A : Fin j → G → Skew n)
    (V : Config G n) (x : G) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z => (rotateSpins A z V x : Amb n)) := by
  rw [show (fun z => (rotateSpins A z V x : Amb n)) =
    ObsJets.rotated 1 (V x) (ObsJets.parameterGenerator (fun i => A i x) 1) from by
      funext z
      simp [ObsJets.rotateSpins_ambient, ObsJets.rotated, ObsJets.parameterGenerator_apply]]
  exact ObsJets.rotated_smooth _ _ _

private theorem smooth_cutoff {G : Type} {n j : ℕ} (A : Fin j → G → Skew n)
    (V : Config G n) (x : G) (v : Amb n) {a b : ℝ} (hab : a < b) :
    let f := fun z => Bg.descendingCutoff a b
      (‖(rotateSpins A z V x : Amb n) - v‖ ^ 2)
    ContDiff ℝ (⊤ : ℕ∞) f ∧ (∀ z, 0 ≤ f z ∧ f z ≤ 1) := by
  obtain ⟨_, _, h⟩ := Bg.RescaledCutoff.proof 0
  obtain ⟨hs, hv, _, _, _⟩ := h a b hab
  exact ⟨hs.comp (((smooth_rotation A V x).sub contDiff_const).norm_sq ℝ), fun z => hv _⟩

theorem cutoff_jets (n : ℕ) (W Kc : ℝ) (hW : 0 < W) (hKc : 0 < Kc) :
    ∃ D : ℝ, 1 ≤ D ∧
      ∀ {𝕜 : Type} [RCLike 𝕜] {G G' : Type} [AddCommGroup G] [AddCommGroup G']
        (X : StepOn 𝕜 n G G') (s : StepState n G G'),
        X.W = W → X.Kc = Kc → 0 < X.u → X.u ≤ 1 → X.u' ≤ 2 * X.u →
        CutoffJets X s D := by
  obtain ⟨D₁, hD₁, hcut₁⟩ := rotating_cutoff_bounds n 8
    (a := Kc ^ 2) (b := (2 * Kc) ^ 2) (by nlinarith) (by positivity)
  obtain ⟨D₂, hD₂, hcut₂⟩ := rotating_cutoff_bounds n 8
    (a := (2 * Kc) ^ 2) (b := (3 * Kc) ^ 2) (by nlinarith) (by positivity)
  obtain ⟨D₃, hD₃, hcut₃⟩ := rotating_cutoff_bounds n 8
    (a := W ^ 2) (b := (2 * W) ^ 2) (by nlinarith) (by positivity)
  let D := 2 * max (max D₁ D₂) D₃
  have hD : 1 ≤ D := by dsimp [D]; linarith [le_max_right (max D₁ D₂) D₃]
  have h1 : 2 * D₁ ≤ D := by dsimp [D]; gcongr; exact
    (le_max_left D₁ D₂).trans (le_max_left _ _)
  have h2 : 2 * D₂ ≤ D := by dsimp [D]; gcongr; exact
    (le_max_right D₁ D₂).trans (le_max_left _ _)
  have h3 : 2 * D₃ ≤ D := by dsimp [D]; gcongr; exact le_max_right _ _
  refine ⟨D, hD, ?_⟩
  intro 𝕜 G G' _ _ _ X s hXW hXK hu hu' hu''
  refine ⟨hD, ?_, ?_, ?_⟩
  · intro j A x f
    have he : f = fun z => Bg.descendingCutoff (Kc ^ 2 * X.u ^ 2) ((2*Kc)^2 * X.u^2)
        (‖(rotateSpins A z s.V (X.T.blockOf X.g X.T' x) : Amb n) - s.q x‖ ^ 2) := by
      funext z
      simp only [f, StepOn.cutA, StepOn.turnSq, StepOn.parent, hXK, norm_sub_rev]
      congr 1 <;> ring
    rw [he]
    have hh := hcut₁ A s.V (X.T.blockOf X.g X.T' x) (s.q x) X.u hu hu'
    have hh' := smooth_cutoff A s.V (X.T.blockOf X.g X.T' x) (s.q x)
      (a := Kc ^ 2 * X.u ^ 2) (b := (2*Kc)^2 * X.u^2) (by
        apply mul_lt_mul_of_pos_right _ (by positivity)
        nlinarith)
    refine ⟨hh'.1, hh'.2, fun hA k hk => ?_⟩
    exact ((hh fun i v => (hA i _ v).trans
      (mul_le_mul_of_nonneg_right hu'' (norm_nonneg _))).2.2 k hk).trans
      (pow_le_pow_left₀ (by positivity) (by rw [mul_comm D₁ 2]; gcongr) _)
  · intro j A x f
    have he : f = fun z => Bg.descendingCutoff ((2*Kc)^2 * X.u^2) ((3*Kc)^2 * X.u^2)
        (‖(rotateSpins A z s.V (X.T.blockOf X.g X.T' x) : Amb n) - s.q x‖ ^ 2) := by
      funext z
      simp only [f, StepOn.cutB, StepOn.turnSq, StepOn.parent, hXK, norm_sub_rev]
      congr 1 <;> ring
    rw [he]
    have hh := hcut₂ A s.V (X.T.blockOf X.g X.T' x) (s.q x) X.u hu hu'
    have hh' := smooth_cutoff A s.V (X.T.blockOf X.g X.T' x) (s.q x)
      (a := (2*Kc)^2 * X.u ^ 2) (b := (3*Kc)^2 * X.u^2) (by
        apply mul_lt_mul_of_pos_right _ (by positivity)
        nlinarith)
    refine ⟨hh'.1, hh'.2, fun hA k hk => ?_⟩
    exact ((hh fun i v => (hA i _ v).trans
      (mul_le_mul_of_nonneg_right hu'' (norm_nonneg _))).2.2 k hk).trans
      (pow_le_pow_left₀ (by positivity) (by rw [mul_comm D₂ 2]; gcongr) _)
  · intro j A a f
    cases a with
    | inl e =>
      obtain ⟨_, _, hc⟩ := Bg.RescaledCutoff.proof 0
      obtain ⟨_, h01, _, _, _⟩ := hc ((X.u / 4)^2) ((X.u/2)^2) (by nlinarith)
      dsimp only [f, StepOn.profile, Sum.elim_inl]
      refine ⟨contDiff_const, fun _ => h01 _, fun _ k hk => ?_⟩
      by_cases hk0 : k = 0
      · subst k
        rw [norm_iteratedFDeriv_zero, pow_zero, Real.norm_of_nonneg (h01 _).1]
        exact (h01 _).2
      · rw [iteratedFDeriv_const_of_ne hk0, Pi.zero_apply, norm_zero]
        positivity
    | inr Y =>
      have he : f = fun z => Bg.descendingCutoff (W^2 * X.u^2) ((2*W)^2 * X.u^2)
          (‖(rotateSpins A z s.V Y : Amb n) - X.chosen (fun _ => none) s.q Y‖ ^ 2) := by
        funext z
        simp only [f, StepOn.profile, Sum.elim_inr, hXW]
        congr 1 <;> ring
      rw [he]
      have hh := hcut₃ A s.V Y (X.chosen (fun _ => none) s.q Y) X.u hu hu'
      have hh' := smooth_cutoff A s.V Y (X.chosen (fun _ => none) s.q Y)
        (a := W^2 * X.u ^ 2) (b := (2*W)^2 * X.u^2) (by
          apply mul_lt_mul_of_pos_right _ (by positivity)
          nlinarith)
      refine ⟨hh'.1, hh'.2, fun hA k hk => ?_⟩
      exact ((hh fun i v => (hA i _ v).trans
        (mul_le_mul_of_nonneg_right hu'' (norm_nonneg _))).2.2 k hk).trans
        (pow_le_pow_left₀ (by positivity) (by rw [mul_comm D₃ 2]; gcongr) _)

theorem att_jets {D : ℝ} (hcut : CutoffJets X s D) {j r : ℕ} (hr : r ≤ 8)
    (P : Finset G') (A : Fin j → G' → Skew n)
    (hA : ∀ i y v, ‖Matrix.toEuclideanLin (A i y : Matrix (Fin n) (Fin n) ℝ) v‖ ≤
      X.u' * ‖v‖) :
    let f := fun z => X.att {s with V := rotateSpins A z s.V} P
    ContDiffAt ℝ r f 0 ∧
    ∀ k ≤ r, ‖iteratedFDeriv ℝ k f 0‖ ≤ (D * (j + 1) * (X.free s.B s.m).card) ^ k := by
  classical
  let S := (X.free s.B s.m).filter fun x =>
    X.T.blockOf X.g X.T' x ∈ wide X.g X.T' X.M 10 P
  let f := fun x z => X.cutB (X.turnSq (rotateSpins A z s.V) s.q x)
  have h := product_deriv_bound (f := f) (a := fun _ => 1)
    (c := fun _ => D * (j + 1)) (r := r) (x := 0) S
    (fun _ _ => zero_le_one) (fun _ _ => by positivity [hcut.one_le])
    (fun x _ => ((hcut.cutB A x).1.of_le (by simp)).contDiffAt)
    (fun x _ k hk => by simpa only [one_mul] using (hcut.cutB A x).2.2 hA k (hk.trans hr))
  refine ⟨h.1, fun k hk => (h.2 k hk).trans ?_⟩
  simp only [Finset.prod_const_one, one_mul, Finset.sum_const, nsmul_eq_mul]
  have hS : (S.card : ℝ) ≤ (X.free s.B s.m).card := by exact_mod_cast Finset.card_filter_le _ _
  rw [mul_comm (S.card : ℝ)]
  exact pow_le_pow_left₀ (by positivity [hcut.one_le])
    (mul_le_mul_of_nonneg_left hS (by positivity [hcut.one_le])) _

theorem chart_jets {D : ℝ} (hcut : CutoffJets X s D) {j r : ℕ} (hr : r ≤ 8)
    (o : G') (A : Fin j → G' → Skew n)
    (hA : ∀ i y v, ‖Matrix.toEuclideanLin (A i y : Matrix (Fin n) (Fin n) ℝ) v‖ ≤
      X.u' * ‖v‖) :
    ContDiffAt ℝ r (fun z => X.factor {s with V := rotateSpins A z s.V} (.chart o)) 0 ∧
    ∀ k ≤ r, ‖iteratedFDeriv ℝ k
      (fun z => X.factor {s with V := rotateSpins A z s.V} (.chart o)) 0‖ ≤
        (D * (j + 1) * (X.free s.B s.m).card) ^ k := by
  classical
  let S := (X.free s.B s.m).filter fun x => X.T.blockOf X.g X.T' x = o ∧
    ¬ X.Near s.m 14 (X.T.sitePlace x)
  let f := fun x z => X.cutA (X.turnSq (rotateSpins A z s.V) s.q x)
  have h := product_deriv_bound (f := f) (a := fun _ => 1)
    (c := fun _ => D * (j + 1)) (r := r) (x := 0) S
    (fun _ _ => zero_le_one) (fun _ _ => by positivity [hcut.one_le])
    (fun x _ => ((hcut.cutA A x).1.of_le (by simp)).contDiffAt)
    (fun x _ k hk => by simpa only [one_mul] using (hcut.cutA A x).2.2 hA k (hk.trans hr))
  have h01 : 0 ≤ ∏ x ∈ S, f x 0 ∧ ∏ x ∈ S, f x 0 ≤ 1 := by
    exact ⟨Finset.prod_nonneg fun x _ => ((hcut.cutA A x).2.1 0).1,
      by
        simpa using (Finset.prod_le_prod₀ (s := S) (g := fun _ => (1 : ℝ))
          (fun x _ => ((hcut.cutA A x).2.1 0).1) (fun x _ => ((hcut.cutA A x).2.1 0).2))⟩
  have hS : (S.card : ℝ) ≤ (X.free s.B s.m).card := by exact_mod_cast Finset.card_filter_le _ _
  have hb (k) (hk : k ≤ r) : ‖iteratedFDeriv ℝ k (fun z => ∏ x ∈ S, f x z) 0‖ ≤
      (D * (j + 1) * (X.free s.B s.m).card) ^ k := by
    refine (h.2 k hk).trans ?_
    simp only [Finset.prod_const_one, one_mul, Finset.sum_const, nsmul_eq_mul]
    rw [mul_comm (S.card : ℝ)]
    exact pow_le_pow_left₀ (by positivity [hcut.one_le])
      (mul_le_mul_of_nonneg_left hS (by positivity [hcut.one_le])) _
  obtain ⟨hsc, hbc⟩ := complement_deriv h.1 h01 hb
  obtain ⟨hs, hb'⟩ := cast_deriv (𝕜 := 𝕜) hsc
  exact ⟨hs, fun k hk => (hb' k hk).trans_le (hbc k hk)⟩

theorem rotate_zero {j n : ℕ} {G : Type} (A : Fin j → G → Skew n)
    (V : Config G n) : rotateSpins A 0 V = V := by
  funext x
  apply Subtype.ext
  rw [ObsJets.rotateSpins_ambient]
  have h : (∑ i : Fin j, (0 : ℝ) • ObsJets.matrixEnd n (A i x)) = 0 :=
    Finset.sum_eq_zero fun i _ => by
      ext v
      simp
  change NormedSpace.exp (∑ i : Fin j, (0 : ℝ) • ObsJets.matrixEnd n (A i x)) (V x : Amb n) = _
  rw [h, NormedSpace.exp_zero]
  rfl

theorem turnSq_continuous {j : ℕ} (A : Fin j → G' → Skew n) (x : G) :
    Continuous (fun z => X.turnSq (rotateSpins A z s.V) s.q x) := by
  change Continuous (fun z => ‖(s.q x : Amb n) -
    (rotateSpins A z s.V (X.T.blockOf X.g X.T' x) : Amb n)‖ ^ 2)
  exact (continuous_const.sub (smooth_rotation A s.V _).continuous).norm.pow 2

/-- A factor's second cutoff vanishes on a whole neighbourhood if the state is outside its
closed support. -/
theorem att_zero_germ {j : ℕ} (A : Fin j → G' → Skew n) (P : Finset G')
    (hu : 0 < X.u) (hK : 0 < X.Kc) (h : ¬ X.IsSmall s (wide X.g X.T' X.M 10 P)) :
    (fun z => X.att {s with V := rotateSpins A z s.V} P) =ᶠ[nhds 0] fun _ => 0 := by
  classical
  simp only [StepOn.IsSmall, not_forall, not_le] at h
  obtain ⟨x, hx, hxp, hbig⟩ := h
  obtain ⟨_, _, hc⟩ := Bg.RescaledCutoff.proof 0
  obtain ⟨_, _, _, hzero, _⟩ := hc ((2*X.Kc*X.u)^2) ((3*X.Kc*X.u)^2) (by
    have hp := mul_pos hK hu
    nlinarith [sq_pos_of_pos hp])
  have he : ∀ᶠ z in nhds (0 : Fin j → ℝ), (3*X.Kc*X.u)^2 <
      X.turnSq (rotateSpins A z s.V) s.q x := by
    apply continuousAt_const.eventually_lt (turnSq_continuous X s A x).continuousAt
    simpa only [rotate_zero] using hbig
  filter_upwards [he] with z hz
  unfold StepOn.att
  exact Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨hx,hxp⟩) (hzero _ hz.le)

/-- All chart differences vanish locally away from their closed failure event. -/
theorem chart_zero_germ {j : ℕ} (A : Fin j → G' → Skew n) (o : G')
    (hu : 0 < X.u) (hK : 0 < X.Kc) (h : ¬ X.Fails s (.chart o)) :
    (fun z => X.factor {s with V := rotateSpins A z s.V} (.chart o)) =ᶠ[nhds 0] fun _ => 0 := by
  classical
  let S := (X.free s.B s.m).filter fun x => X.T.blockOf X.g X.T' x = o ∧
    ¬ X.Near s.m 14 (X.T.sitePlace x)
  have hs (x : G) (hx : x ∈ S) : X.turnSq s.V s.q x < (X.Kc * X.u)^2 := by
    obtain ⟨hx, hy, hnear⟩ := Finset.mem_filter.mp hx
    exact lt_of_not_ge fun hh => h ⟨x, hx, hy, hnear, hh⟩
  obtain ⟨_, _, hc⟩ := Bg.RescaledCutoff.proof 0
  obtain ⟨_, _, hone, _, _⟩ := hc ((X.Kc*X.u)^2) ((2*X.Kc*X.u)^2) (by
    have hp := mul_pos hK hu
    nlinarith [sq_pos_of_pos hp])
  have he : ∀ᶠ z : Fin j → ℝ in nhds 0, ∀ x ∈ S,
      X.turnSq (rotateSpins A z s.V) s.q x < (X.Kc * X.u)^2 := by
    refine (eventually_all_finset S).mpr fun x hx => ?_
    apply (turnSq_continuous X s A x).continuousAt.eventually_lt continuousAt_const
    simpa only [rotate_zero] using hs x hx
  filter_upwards [he] with z hz
  have hp : ∏ x ∈ S, X.cutA (X.turnSq (rotateSpins A z s.V) s.q x) = 1 :=
    Finset.prod_eq_one fun x hx => hone _ (hz x hx).le
  change (((∏ x ∈ S, X.cutA (X.turnSq (rotateSpins A z s.V) s.q x)) - 1 : ℝ) : 𝕜) = 0
  simp [hp]

/-- All profile differences vanish locally away from their closed failure event. -/
theorem profile_zero_germ {j : ℕ} (A : Fin j → G' → Skew n) (a : EdgeOf G ⊕ G')
    (hu : 0 < X.u) (hW : 0 < X.W) (h : ¬ X.Fails s (.prof a)) :
    (fun z => X.factor {s with V := rotateSpins A z s.V} (.prof a)) =ᶠ[nhds 0] fun _ => 0 := by
  classical
  by_cases hnear : X.Near s.m 14 (rowPlace X.g X.T X.T' a)
  · exact Filter.Eventually.of_forall (fun z => by simp [StepOn.factor, StepOn.beyond, hnear])
  cases a with
  | inl e =>
    have hsmall : ‖X.T.diff s.q e‖ < X.u / 4 := lt_of_not_ge fun hh => h ⟨hnear, hh⟩
    obtain ⟨_, _, hc⟩ := Bg.RescaledCutoff.proof 0
    obtain ⟨_, _, hone, _, _⟩ := hc ((X.u/4)^2) ((X.u/2)^2) (by nlinarith)
    have hh : ‖X.T.diff s.q e‖ ^ 2 ≤ (X.u / 4)^2 := by
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hsmall.le
    exact Filter.Eventually.of_forall fun z => by
      simp [StepOn.factor, StepOn.beyond, StepOn.profile, hone _ hh, hnear]
  | inr Y =>
    have hsmall : ‖(s.V Y : Amb n) - X.chosen (fun _ => none) s.q Y‖ < X.W * X.u :=
      lt_of_not_ge fun hh => h ⟨hnear, hh⟩
    obtain ⟨_, _, hc⟩ := Bg.RescaledCutoff.proof 0
    obtain ⟨_, _, hone, _, _⟩ := hc ((X.W*X.u)^2) ((2*X.W*X.u)^2) (by
      have hp := mul_pos hW hu
      nlinarith [sq_pos_of_pos hp])
    have he : ∀ᶠ z : Fin j → ℝ in nhds 0,
        ‖(rotateSpins A z s.V Y : Amb n) - X.chosen (fun _ => none) s.q Y‖ < X.W * X.u := by
      apply ((smooth_rotation A s.V Y).continuous.sub continuous_const).norm.continuousAt
        |>.eventually_lt continuousAt_const
      change ‖(rotateSpins A 0 s.V Y : Amb n) - X.chosen (fun _ => none) s.q Y‖ < _
      simpa only [rotate_zero] using hsmall
    filter_upwards [he] with z hz
    have hh : ‖(rotateSpins A z s.V Y : Amb n) - X.chosen (fun _ => none) s.q Y‖ ^ 2 ≤
        (X.W * X.u)^2 := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hz.le
    simp [StepOn.factor, StepOn.beyond, StepOn.profile, hone _ hh, hnear]

theorem pair_deriv_bound {𝕜 E : Type} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f g : E → 𝕜} {x : E} {r : ℕ} {a b c d : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hf : ContDiffAt ℝ r f x) (hg : ContDiffAt ℝ r g x)
    (hf' : ∀ k ≤ r, ‖iteratedFDeriv ℝ k f x‖ ≤ a * c ^ k)
    (hg' : ∀ k ≤ r, ‖iteratedFDeriv ℝ k g x‖ ≤ b * d ^ k) :
    ContDiffAt ℝ r (fun z => f z * g z) x ∧
      ∀ k ≤ r, ‖iteratedFDeriv ℝ k (fun z => f z * g z) x‖ ≤
        a * b * (c + d) ^ k := by
  let F : Fin 2 → E → 𝕜 := ![f, g]
  let A : Fin 2 → ℝ := ![a, b]
  let C : Fin 2 → ℝ := ![c, d]
  have H := product_deriv_bound (f := F) (a := A) (c := C) (r := r) (x := x) Finset.univ
    (fun i _ => by fin_cases i <;> assumption)
    (fun i _ => by fin_cases i <;> assumption)
    (fun i _ => by fin_cases i <;> assumption)
    (fun i _ => by fin_cases i <;> assumption)
  simpa [Fin.prod_univ_two, Fin.sum_univ_two, F, A, C] using H

theorem constant_bound {𝕜 E : Type} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℕ} {x : E} {z : 𝕜} {a : ℝ} (h : ‖z‖ ≤ a) :
    ContDiffAt ℝ r (fun _ => z) x ∧
      ∀ k ≤ r, ‖iteratedFDeriv ℝ k (fun _ => z) x‖ ≤ a * 0 ^ k := by
  refine ⟨contDiffAt_const, fun k hk => ?_⟩
  by_cases hk0 : k = 0
  · subst k
    simpa [norm_iteratedFDeriv_zero] using h
  · simp [iteratedFDeriv_const_of_ne hk0, zero_pow hk0]

theorem zero_germ_bound {𝕜 E : Type} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {r : ℕ} {x : E} {f : E → 𝕜}
    (h : f =ᶠ[nhds x] fun _ => 0) (d : ℝ) :
    ContDiffAt ℝ r f x ∧
      ∀ k ≤ r, ‖iteratedFDeriv ℝ k f x‖ ≤ 0 * d ^ k := by
  refine ⟨contDiffAt_const.congr_of_eventuallyEq h, fun k hk => ?_⟩
  rw [(h.iteratedFDeriv ℝ k).eq_of_nhds]
  by_cases hk0 : k = 0
  · subst k
    simp
  · simp [iteratedFDeriv_const_of_ne hk0]

open Classical in
/-- Pointwise undifferentiated amplitudes, with failure indicators before integration. -/
@[expose] noncomputable def factorEnvelope (C : ℝ) (w : TermKind → G' → Finset G' → ℝ)
    (N : Finset G → Finset (EdgeOf G) → ℝ) (l : StepLabel G G') : ℝ :=
  match l with
  | .term κ o P p => C * w κ o P ^ (p.val + 1)
  | .old P J => N P J
  | .chart o => if X.Fails s (.chart o) then 1 else 0
  | .prof a => if X.Fails s (.prof a) then 1 else 0
  | _ => 1

/-- The exponent, optional cutoff and signed-weight product estimate at fixed physical spins. -/
theorem factor_jet_bound {r : ℕ} (hr : r ≤ 8) {D C : ℝ} (hcut : CutoffJets X s D)
    (hC : 1 ≤ C) (hpow : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (f : E → 𝕜) (x : E) (p : Fin 3) (w d : ℝ), 0 ≤ w → w ≤ 1 → 0 ≤ d →
      ContDiffAt ℝ r f x →
      (∀ j ≤ r, ‖iteratedFDeriv ℝ j f x‖ ≤ w * d ^ j) →
      ContDiffAt ℝ r (StepOn.powerPart p ∘ f) x ∧
      ∀ j ≤ r, ‖iteratedFDeriv ℝ j (StepOn.powerPart p ∘ f) x‖ ≤
        (C * w ^ (p.val + 1)) * (4 * d) ^ j)
    {w : TermKind → G' → Finset G' → ℝ} (hw : ∀ κ, X.KindBound r κ (w κ))
    (hw' : ∀ κ o P, w κ o P ≤ 1)
    {N : Finset G → Finset (EdgeOf G) → ℝ} (hN : ∀ P J, 0 ≤ N P J)
    (hN' : ∀ P J q, ‖X.K P J q‖ ≤ N P J)
    (hno : ¬ hasOutput s.m) (hu : 0 < X.u) (hK : 0 < X.Kc) (hW : 0 < X.W)
    (l : StepLabel G G') (hB : X.supp l ⊆ s.B) (hgood : X.IsGood s (X.supp l))
    {j : ℕ} (A : Fin j → G' → Skew n)
    (hA : ∀ i y v, ‖Matrix.toEuclideanLin (A i y : Matrix (Fin n) (Fin n) ℝ) v‖ ≤
      X.u' * ‖v‖) :
    let f := fun z => X.factor {s with V := rotateSpins A z s.V} l
    let d := (D + 4) * (j + 1 : ℝ) * ((X.free s.B s.m).card + 1)
    ContDiffAt ℝ r f 0 ∧
      ∀ k ≤ r, ‖iteratedFDeriv ℝ k f 0‖ ≤ factorEnvelope X s C w N l * d ^ k := by
  classical

  intro f d
  have hD := hcut.one_le
  have hd : 0 ≤ d := by dsimp [d]; positivity
  let t := D * (j + 1 : ℝ) * (X.free s.B s.m).card
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have htd : t ≤ d := by dsimp [t, d]; gcongr <;> linarith
  have htd' : t + D * (j + 1 : ℝ) ≤ d := by
    dsimp [t, d]
    calc
      _ = D * (j + 1 : ℝ) * ((X.free s.B s.m).card + 1) := by ring
      _ ≤ _ := by gcongr; linarith
  have htd'' : t + 4 * (j : ℝ) ≤ d := by
    dsimp [t, d]
    nlinarith [mul_nonneg (show 0 ≤ (j : ℝ) * (X.free s.B s.m).card by positivity)
      (show 0 ≤ D by linarith), mul_nonneg (show 0 ≤ D by linarith) (Nat.cast_nonneg j)]
  have hatt P := att_jets X s hcut (r := r) hr P A hA
  have hcast P := cast_deriv (𝕜 := 𝕜) (hatt P).1
  have hatt' P : ∀ k ≤ r,
      ‖iteratedFDeriv ℝ k (fun z => (X.att {s with V := rotateSpins A z s.V} P : 𝕜)) 0‖ ≤
        1 * t ^ k := fun k hk => by
          rw [(hcast P).2 k hk, one_mul]
          exact (hatt P).2 k hk
  cases l with
  | fineMark | blockMark | outMark =>
    have hb := constant_bound (r := r) (x := (0 : Fin j → ℝ)) (z := (1 : 𝕜))
      (a := 1) (by simp)
    exact ⟨hb.1, fun k hk => (hb.2 k hk).trans
      (by simp only [factorEnvelope]; gcongr)⟩
  | old P J =>
    obtain ⟨hs, hb⟩ := constant_bound (r := r) (x := (0 : Fin j → ℝ))
      (hN' P J s.q)
    obtain ⟨hs', hb'⟩ := pair_deriv_bound zero_le_one (hN P J) ht (by norm_num : (0 : ℝ) ≤ 0)
      (hcast (X.place (.old P J))).1 hs (hatt' _) hb
    refine ⟨hs', fun k hk => (hb' k hk).trans ?_⟩
    simp only [one_mul, add_zero, factorEnvelope]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht htd _) (hN P J)
  | chart o =>
    by_cases hfail : X.Fails s (.chart o)
    · obtain ⟨hs, hb⟩ := chart_jets X s hcut (r := r) hr o A hA
      refine ⟨hs, fun k hk => (hb k hk).trans ?_⟩
      simp only [factorEnvelope, ite_eq_left hfail, one_mul]
      exact pow_le_pow_left₀ ht htd _
    · simpa [factorEnvelope, hfail] using zero_germ_bound (r := r)
        (chart_zero_germ X s A o hu hK hfail) d
  | prof a =>
    by_cases hfail : X.Fails s (.prof a)
    · have hnear : ¬ X.Near s.m 14 (rowPlace X.g X.T X.T' a) := by
        cases a <;> exact hfail.1
      let g := fun z => X.profile s.q (rotateSpins A z s.V)
        (X.chosen (fun _ => none) s.q) a
      obtain ⟨hs, h01, hb⟩ := hcut.profile A a
      obtain ⟨hs', hb'⟩ := complement_deriv
        ((hs.of_le (show (r : WithTop ℕ∞) ≤ (⊤ : ℕ∞) by simp)).contDiffAt)
        (h01 0) (fun k hk => hb hA k (hk.trans hr))
      obtain ⟨hsc, hbc⟩ := cast_deriv (𝕜 := 𝕜) hs'
      have hb'' : ∀ k ≤ r, ‖iteratedFDeriv ℝ k (fun z => ((g z - 1 : ℝ) : 𝕜)) 0‖ ≤
          1 * (D * (j + 1)) ^ k := by
        intro k hk
        rw [hbc k hk, one_mul]
        exact hb' k hk
      obtain ⟨hsm, hbm⟩ := pair_deriv_bound zero_le_one zero_le_one ht
        (by positivity) (hcast (X.place (.prof a))).1 hsc (hatt' _) hb''
      have he : f = fun z => (X.att {s with V := rotateSpins A z s.V} (X.place (.prof a)) : 𝕜) *
          ((g z - 1 : ℝ) : 𝕜) := by
        funext z
        simp [f, g, StepOn.factor, StepOn.beyond, hnear]
      rw [he]
      refine ⟨hsm, fun k hk => (hbm k hk).trans ?_⟩
      simp only [one_mul, factorEnvelope, ite_eq_left hfail]
      exact pow_le_pow_left₀ (by positivity) htd' _
    · simpa [factorEnvelope, hfail] using zero_germ_bound (r := r)
        (profile_zero_germ X s A a hu hW hfail) d
  | term κ o P p =>
    have hB' : X.supp (.term κ o P 0) ⊆ s.B := hB
    have hgood' : X.IsGood s (X.supp (.term κ o P 0)) := hgood
    by_cases hsmall : X.IsSmall s (wide X.g X.T' X.M 10 (X.place (.term κ o P 0)))
    · have hjet := (hw κ).jet s o P hB' hgood' hsmall hno
      let g := fun z => X.expo {s with V := rotateSpins A z s.V} κ o P
      have hb' (k : ℕ) (hk : k ≤ r) :
          ‖iteratedFDeriv ℝ k g 0‖ ≤ w κ o P * (j : ℝ) ^ k :=
        jetAt_opNorm hjet A hA k hk
      obtain ⟨hsp, hbp⟩ := hpow g 0 p (w κ o P) j ((hw κ).nonneg o P)
        (hw' κ o P) (Nat.cast_nonneg _) (hjet.1 j A) hb'
      obtain ⟨hsm,hbm⟩ := pair_deriv_bound zero_le_one
        (by positivity [(hw κ).nonneg o P]) ht (by positivity)
        (hcast (X.place (.term κ o P p))).1 hsp (hatt' _) hbp
      refine ⟨hsm, fun k hk => (hbm k hk).trans ?_⟩
      simp only [one_mul, factorEnvelope]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) htd'' _)
        (by positivity [(hw κ).nonneg o P])
    · have hzero := att_zero_germ X s A (X.place (.term κ o P 0)) hu hK hsmall
      have he : f =ᶠ[nhds 0] fun _ => 0 := by
        filter_upwards [hzero] with z hz
        have hz' : X.att {s with V := rotateSpins A z s.V} (X.place (.term κ o P p)) = 0 := hz
        simp [f, StepOn.factor, hz']
      obtain ⟨hs, hb⟩ := zero_germ_bound (r := r) he d
      refine ⟨hs, fun k hk => (hb k hk).trans ?_⟩
      simp only [zero_mul, factorEnvelope]
      positivity [(hw κ).nonneg o P]

theorem factorEnvelope_nonneg {C : ℝ} (hC : 0 ≤ C)
    {w : TermKind → G' → Finset G' → ℝ} (hw : ∀ κ o P, 0 ≤ w κ o P)
    {N : Finset G → Finset (EdgeOf G) → ℝ} (hN : ∀ P J, 0 ≤ N P J)
    (l : StepLabel G G') : 0 ≤ factorEnvelope X s C w N l := by
  classical
  cases l <;> simp [factorEnvelope, hN, mul_nonneg hC (pow_nonneg (hw ..) _)]
  all_goals split <;> norm_num

theorem factor_smooth {r : ℕ} {D : ℝ} (hcut : CutoffJets X s D)
    {w : TermKind → G' → Finset G' → ℝ} (hw : ∀ κ, X.KindBound r κ (w κ))
    (hno : ¬ hasOutput s.m) (hu : 0 < X.u) (hK : 0 < X.Kc)
    (l : StepLabel G G') (hB : X.supp l ⊆ s.B) (hgood : X.IsGood s (X.supp l))
    {j : ℕ} (A : Fin j → G' → Skew n) :
    ContDiffAt ℝ r (fun z => X.factor {s with V := rotateSpins A z s.V} l) 0 := by
  classical
  have hatt (P : Finset G') : ContDiffAt ℝ r
      (fun z => X.att {s with V := rotateSpins A z s.V} P) 0 := by
    dsimp only [StepOn.att]
    apply contDiffAt_prod
    intro x hx
    exact ((hcut.cutB A x).1.of_le (by simp)).contDiffAt
  have hcast P := (cast_deriv (𝕜 := 𝕜) (hatt P)).1
  cases l with
  | fineMark | blockMark | outMark => exact contDiffAt_const
  | old P J => exact (hcast _).mul (contDiffAt_const (c := X.K P J s.q))
  | chart o =>
    have h : ContDiffAt ℝ r (fun z =>
        ∏ x ∈ (X.free s.B s.m).filter fun x => X.T.blockOf X.g X.T' x = o ∧
          ¬ X.Near s.m 14 (X.T.sitePlace x),
          X.cutA (X.turnSq (rotateSpins A z s.V) s.q x)) 0 := by
      apply contDiffAt_prod
      intro x hx
      exact ((hcut.cutA A x).1.of_le (by simp)).contDiffAt
    exact (cast_deriv (𝕜 := 𝕜) (h.sub contDiffAt_const)).1
  | prof a =>
    by_cases hnear : X.Near s.m 14 (rowPlace X.g X.T X.T' a)
    · simpa [StepOn.factor, StepOn.beyond, hnear] using
        (contDiffAt_const (c := (0 : 𝕜)) (x := (0 : Fin j → ℝ)) (n := (r : WithTop ℕ∞)))
    · have hs : ContDiffAt ℝ r (fun z =>
          X.profile s.q (rotateSpins A z s.V) (X.chosen (fun _ => none) s.q) a) 0 :=
        ((hcut.profile A a).1.of_le (by simp)).contDiffAt
      simpa [StepOn.factor, StepOn.beyond, hnear] using (hcast (X.place (.prof a))).mul
        (cast_deriv (𝕜 := 𝕜) (hs.sub (contDiffAt_const (c := (1 : ℝ))))).1
  | term κ o P p =>
    by_cases hs : X.IsSmall s (wide X.g X.T' X.M 10 (X.place (.term κ o P 0)))
    · have h := (hw κ).jet s o P hB hgood hs hno
      have hg := h.1 j A
      have hp : ContDiffAt ℝ r (fun z =>
          StepOn.powerPart p (X.expo {s with V := rotateSpins A z s.V} κ o P)) 0 := by
        fin_cases p
        · exact hg
        · exact (hg.pow 2).div_const _
        · exact (((NormedSpace.exp_analytic (𝕂 := ℝ) _).contDiffAt.comp _ hg).sub
            contDiffAt_const).sub hg |>.sub ((hg.pow 2).div_const _)
      exact (hcast (X.place (.term κ o P p))).mul hp
    · have hzero := att_zero_germ X s A (X.place (.term κ o P 0)) hu hK hs
      apply (contDiffAt_const (c := (0 : 𝕜))).congr_of_eventuallyEq
      filter_upwards [hzero] with z hz
      have hz' : X.att {s with V := rotateSpins A z s.V} (X.place (.term κ o P p)) = 0 := hz
      simp [StepOn.factor, hz']

end SigmaModel.IntegralBase

