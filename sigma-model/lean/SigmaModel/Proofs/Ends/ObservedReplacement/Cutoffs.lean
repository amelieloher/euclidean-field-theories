module

public import SigmaModel.Proofs.Ends.ObservedReplacement.Rotation
public import SigmaModel.Defs.Compact.Tests
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# The observation weights of `CompactObservedReplacement` (P2:L1710–1714)

The cutoffs of the mean lengths at both ends and the bump in `|Ou - u'|`, normalised with respect
to the Haar probability. The product is smooth in the two block means.
-/

@[expose] public section

open MeasureTheory SigmaModel.Compact

namespace SigmaModel.CompactObservedReplacement

noncomputable section

/-- Cutoff of a squared mean length: zero below `(5/8)²`, one above `(3/4)²`. -/
def chiF (t : ℝ) : ℝ := Real.smoothTransition ((64 * t - 25) / 11)

/-- Bump of a squared distance: one below `1/32`, zero above `1/16`. -/
def betaF (s : ℝ) : ℝ := Real.smoothTransition (2 - 32 * s)

theorem chiF_nonneg (t : ℝ) : 0 ≤ chiF t := Real.smoothTransition.nonneg _

theorem chiF_le_one (t : ℝ) : chiF t ≤ 1 := Real.smoothTransition.le_one _

theorem betaF_nonneg (s : ℝ) : 0 ≤ betaF s := Real.smoothTransition.nonneg _

theorem betaF_le_one (s : ℝ) : betaF s ≤ 1 := Real.smoothTransition.le_one _

theorem contDiff_chiF : ContDiff ℝ (⊤ : ℕ∞) chiF :=
  Real.smoothTransition.contDiff.comp
    (((contDiff_const.mul contDiff_id).sub contDiff_const).div_const _)

theorem contDiff_betaF : ContDiff ℝ (⊤ : ℕ∞) betaF :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))

theorem chiF_zero {t : ℝ} (h : t ≤ 25 / 64) : chiF t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))

theorem chiF_one {t : ℝ} (h : 36 / 64 ≤ t) : chiF t = 1 :=
  Real.smoothTransition.one_of_one_le (by
    rw [le_div_iff₀ (by norm_num)]
    linarith)

theorem lt_of_chiF_pos {t : ℝ} (h : 0 < chiF t) : 25 / 64 < t := by
  by_contra hc
  rw [chiF_zero (not_lt.mp hc)] at h
  exact lt_irrefl _ h

theorem lt_of_betaF_pos {s : ℝ} (h : 0 < betaF s) : s < 1 / 16 := by
  by_contra hc
  have h0 : betaF s = 0 := Real.smoothTransition.zero_of_nonpos (by linarith [not_lt.mp hc])
  rw [h0] at h
  exact lt_irrefl _ h

theorem betaF_zero : betaF 0 = 1 :=
  Real.smoothTransition.one_of_one_le (by norm_num)

/-- A fixed unit vector. -/
def pole : Sph 3 :=
  ⟨EuclideanSpace.single 0 1, by simp⟩

theorem continuous_betaF_op (a b : E) :
    Continuous fun g : G => betaF (‖op g a - b‖ ^ 2) :=
  contDiff_betaF.continuous.comp
    (((continuous_op.clm_apply continuous_const).sub continuous_const).norm.pow 2)

/-- The mass of the bump. -/
def bumpMass : ℝ := ∫ g, betaF (‖op g (pole : E) - pole‖ ^ 2) ∂haar

theorem integrable_betaF_op (a b : E) :
    Integrable (fun g : G => betaF (‖op g a - b‖ ^ 2)) haar :=
  (continuous_betaF_op a b).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem bumpMass_pos : 0 < bumpMass := by
  refine (continuous_betaF_op _ _).integral_pos_of_hasCompactSupport_nonneg_nonzero
    (x := 1) (HasCompactSupport.of_compactSpace _) (fun _ => betaF_nonneg _) ?_
  simp [betaF_zero]

theorem bumpMass_le_one : bumpMass ≤ 1 := by
  have h := integral_mono (integrable_betaF_op (pole : E) pole) (integrable_const (1 : ℝ))
    fun g => betaF_le_one _
  simpa [bumpMass] using h

/-- Haar invariance: the mass of the bump does not depend on the two unit vectors. -/
theorem integral_betaF_op (a b : Sph 3) :
    ∫ g, betaF (‖op g (a : E) - b‖ ^ 2) ∂haar = bumpMass := by
  obtain ⟨P, hP⟩ := exists_turnSpin pole a
  obtain ⟨Q, hQ⟩ := exists_turnSpin pole b
  let f : G → ℝ := fun g => betaF (‖op g (pole : E) - pole‖ ^ 2)
  have h : ∀ g : G, betaF (‖op g (a : E) - b‖ ^ 2) = f (Q⁻¹ * g * P) := by
    intro g
    have h1 : op g (a : E) - b = op Q (op (Q⁻¹ * g * P) pole - pole) := by
      rw [map_sub, ← op_mul, show Q * (Q⁻¹ * g * P) = g * P by group, op_mul,
        ← turnSpin_val P, hP, ← turnSpin_val Q, hQ]
    simp only [f, h1, norm_op]
  simp only [h, mul_assoc]
  rw [integral_mul_right_eq_self (fun x => f (Q⁻¹ * x)) P,
    integral_mul_left_eq_self f Q⁻¹]
  rfl

/-- The weight of one observation, with the observation rotation given as an operator. -/
def phiOp (m m' : E) (B : E →L[ℝ] E) : ℝ :=
  chiF (‖m‖ ^ 2) * chiF (‖m'‖ ^ 2) * betaF (‖B (hat m) - hat m'‖ ^ 2) / bumpMass

theorem contDiffAt_hat_comp {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {f : X → E}
    {x : X} (h : f x ≠ 0) (hf : ContDiffAt ℝ (⊤ : ℕ∞) f x) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun y => hat (f y)) x :=
  ((hf.norm ℝ h).inv (norm_ne_zero_iff.mpr h)).smul hf

theorem ne_zero_of_le_sq_norm {m : E} (h : ¬‖m‖ ^ 2 < 25 / 64) : m ≠ 0 := by
  rintro rfl
  exact h (by norm_num)

theorem contDiffAt_phiOp_comp {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m m' : X → E} {B : X → (E →L[ℝ] E)} (z : X) (hm : ContDiffAt ℝ (⊤ : ℕ∞) m z)
    (hm' : ContDiffAt ℝ (⊤ : ℕ∞) m' z) (hB : ContDiffAt ℝ (⊤ : ℕ∞) B z) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun w => phiOp (m w) (m' w) (B w)) z := by
  have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun w => ‖m w‖ ^ 2) z := hm.norm_sq ℝ
  have h2 : ContDiffAt ℝ (⊤ : ℕ∞) (fun w => ‖m' w‖ ^ 2) z := hm'.norm_sq ℝ
  by_cases h : ‖m z‖ ^ 2 < 25 / 64
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [h1.continuousAt.eventually_lt_const h] with w hw
    simp [phiOp, chiF_zero (le_of_lt hw)]
  by_cases h' : ‖m' z‖ ^ 2 < 25 / 64
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [h2.continuousAt.eventually_lt_const h'] with w hw
    simp [phiOp, chiF_zero (le_of_lt hw)]
  have h3 := contDiffAt_hat_comp (ne_zero_of_le_sq_norm h) (f := m) (x := z) hm
  have h4 := contDiffAt_hat_comp (ne_zero_of_le_sq_norm h') (f := m') (x := z) hm'
  have h6 : ContDiffAt ℝ (⊤ : ℕ∞) (fun w => B w (hat (m w)) - hat (m' w)) z :=
    (hB.clm_apply h3).sub h4
  have h5 : ContDiffAt ℝ (⊤ : ℕ∞) (fun w => betaF (‖B w (hat (m w)) - hat (m' w)‖ ^ 2)) z :=
    contDiff_betaF.contDiffAt.comp z (h6.norm_sq ℝ)
  have h7 : ContDiffAt ℝ (⊤ : ℕ∞) (fun w => chiF (‖m w‖ ^ 2) * chiF (‖m' w‖ ^ 2)) z :=
    (contDiff_chiF.contDiffAt.comp z h1).mul (contDiff_chiF.contDiffAt.comp z h2)
  exact (h7.mul h5).div_const _

theorem contDiff_phiOp :
    ContDiff ℝ (⊤ : ℕ∞) fun z : (E × E) × (E →L[ℝ] E) => phiOp z.1.1 z.1.2 z.2 :=
  contDiff_iff_contDiffAt.mpr fun z =>
    contDiffAt_phiOp_comp z (contDiff_fst.comp contDiff_fst).contDiffAt
      (contDiff_snd.comp contDiff_fst).contDiffAt contDiff_snd.contDiffAt

/-- The weight of one observation. -/
def phi (m m' : E) (g : G) : ℝ := phiOp m m' (op g)

theorem continuous_phi : Continuous fun z : (E × E) × G => phi z.1.1 z.1.2 z.2 := by
  have h1 : Continuous fun w : (E × E) × (E →L[ℝ] E) => phiOp w.1.1 w.1.2 w.2 :=
    contDiff_phiOp.continuous
  have h2 : Continuous fun z : (E × E) × G => ((z.1, op z.2) : (E × E) × (E →L[ℝ] E)) :=
    continuous_fst.prodMk (continuous_op.comp continuous_snd)
  exact Continuous.comp (g := fun w : (E × E) × (E →L[ℝ] E) => phiOp w.1.1 w.1.2 w.2)
    (f := fun z : (E × E) × G => ((z.1, op z.2) : (E × E) × (E →L[ℝ] E))) h1 h2

theorem phi_nonneg (m m' : E) (g : G) : 0 ≤ phi m m' g :=
  div_nonneg (mul_nonneg (mul_nonneg (chiF_nonneg _) (chiF_nonneg _)) (betaF_nonneg _))
    bumpMass_pos.le

theorem phi_le (m m' : E) (g : G) : phi m m' g ≤ bumpMass⁻¹ := by
  have h : chiF (‖m‖ ^ 2) * chiF (‖m'‖ ^ 2) * betaF (‖op g (hat m) - hat m'‖ ^ 2) ≤ 1 :=
    (mul_le_of_le_one_left (betaF_nonneg _)
      ((mul_le_of_le_one_left (chiF_nonneg _) (chiF_le_one _)).trans (chiF_le_one _))).trans
      (betaF_le_one _)
  rw [phi, phiOp, div_eq_mul_inv]
  exact mul_le_of_le_one_left (inv_nonneg.mpr bumpMass_pos.le) h

/-- Where the weight is positive, both means are long and the rotated direction is close. -/
theorem of_phi_pos {m m' : E} {g : G} (h : 0 < phi m m' g) :
    5 / 8 < ‖m‖ ∧ 5 / 8 < ‖m'‖ ∧ ‖op g (hat m) - hat m'‖ < 1 / 4 := by
  unfold phi phiOp at h
  have h0 := (div_pos_iff_of_pos_right bumpMass_pos).mp h
  have h1 := pos_of_mul_pos_left h0 (betaF_nonneg _)
  have h2 := pos_of_mul_pos_right h0 (mul_nonneg (chiF_nonneg _) (chiF_nonneg _))
  have hm := lt_of_chiF_pos (pos_of_mul_pos_left h1 (chiF_nonneg _))
  have hm' := lt_of_chiF_pos (pos_of_mul_pos_right h1 (chiF_nonneg _))
  have hd := lt_of_betaF_pos h2
  have hsq : ∀ {x c : ℝ}, 0 ≤ c → c ^ 2 < x ^ 2 → 0 ≤ x → c < x :=
    fun hc h hx => (sq_lt_sq₀ hc hx).mp h
  refine ⟨hsq (by norm_num) (by linarith) (norm_nonneg _),
    hsq (by norm_num) (by linarith) (norm_nonneg _), ?_⟩
  exact (sq_lt_sq₀ (norm_nonneg _) (by norm_num)).mp (by linarith)

theorem hat_isometry (a : E ≃ₗᵢ[ℝ] E) (m : E) : hat (a m) = a (hat m) := by
  unfold hat
  rw [a.norm_map, map_smul]

theorem phi_conj (a : E ≃ₗᵢ[ℝ] E) (m m' : E) (g : G) :
    phi (a m) (a m') (conj a g) = phi m m' g := by
  simp only [phi, phiOp, hat_isometry, op_conj_apply, ← map_sub, a.norm_map]

theorem norm_hat {m : E} (hm : m ≠ 0) : ‖hat m‖ = 1 := by
  unfold hat
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hm)]

/-- The Haar integral of the weight of one observation: the two cutoffs of the mean lengths. -/
theorem integral_phi (m m' : E) :
    ∫ g, phi m m' g ∂haar = chiF (‖m‖ ^ 2) * chiF (‖m'‖ ^ 2) := by
  have h : ∀ g, phi m m' g = chiF (‖m‖ ^ 2) * chiF (‖m'‖ ^ 2) / bumpMass *
      betaF (‖op g (hat m) - hat m'‖ ^ 2) := fun g => by
    unfold phi phiOp
    ring
  simp only [h, integral_const_mul]
  by_cases hm : m = 0
  · subst hm
    rw [chiF_zero (by norm_num)]
    simp
  by_cases hm' : m' = 0
  · subst hm'
    rw [chiF_zero (t := ‖(0 : E)‖ ^ 2) (by norm_num)]
    simp
  have h1 := integral_betaF_op ⟨hat m, by simpa using norm_hat hm⟩
    ⟨hat m', by simpa using norm_hat hm'⟩
  change ∫ g, betaF (‖op g (hat m) - hat m'‖ ^ 2) ∂haar = bumpMass at h1
  rw [h1, div_mul_cancel₀ _ bumpMass_pos.ne']

end

end SigmaModel.CompactObservedReplacement
