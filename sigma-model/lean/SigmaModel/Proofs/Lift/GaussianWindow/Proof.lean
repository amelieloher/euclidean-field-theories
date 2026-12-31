module

public import SigmaModel.Statements.Lift.GaussianBounds
public import SigmaModel.Proofs.Lift.GaussianWindow.Tail
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
`LiftGaussianWindow`, scalar localization of the angle integral (L3967–L3979).
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Matrix

namespace SigmaModel.LiftGaussianWindow

open Bg Bg.Homotopy LiftFlatScore Tools

variable {I : Type*} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
private theorem angle_norm_le (m z ζ : I → ℝ) (θ : ℝ) :
    ‖gaussianAngle m z ζ θ‖ ≤ 2 * ‖m‖ + ‖z‖ + ‖ζ‖ := by
  rw [angle_eq]
  have hc : ‖Real.cos θ • (z - m)‖ ≤ ‖z‖ + ‖m‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)).trans
      (norm_sub_le _ _)
  have hs : ‖Real.sin θ • ζ‖ ≤ ‖ζ‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one _)
  have h := (norm_add_le (m + Real.cos θ • (z - m)) (Real.sin θ • ζ)).trans
    (add_le_add ((norm_add_le m _).trans (add_le_add (le_refl _) hc)) hs)
  linarith

private theorem window_gap (B u v : ℝ) (hB : 0 < B) (hu : 45 < u) (hv : u < v) :
    ∃ a : ℝ, 1 < a ∧ ∀ s ≥ a,
      2 * B * s ^ (45 : ℕ) + 2 * s ^ u + s ≤ s ^ v := by
  obtain ⟨a, ha⟩ := tendsto_atTop_atTop.mp (tendsto_rpow_atTop (sub_pos.mpr hv)) (2 * B + 3)
  refine ⟨max 2 a, by linarith [le_max_left (2 : ℝ) a], fun s hs => ?_⟩
  have hs1 : 1 ≤ s := by linarith [(le_max_left (2 : ℝ) a).trans hs]
  have hs0 : 0 < s := zero_lt_one.trans_le hs1
  have h1 : s ^ (45 : ℕ) ≤ s ^ u := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hs1 (by exact_mod_cast hu.le)
  have h2 : s ≤ s ^ u := calc
    s = s ^ (1 : ℝ) := (Real.rpow_one s).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hs1 (by linarith)
  calc
    _ ≤ (2 * B + 3) * s ^ u := by
      linarith [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * B)]
    _ ≤ s ^ (v - u) * s ^ u :=
      mul_le_mul_of_nonneg_right (ha s ((le_max_right _ _).trans hs)) (by positivity)
    _ = _ := by rw [← Real.rpow_add hs0]; congr 1; ring

private noncomputable def angles : Measure ℝ := volume.restrict (Ioc 0 (Real.pi / 2))

private local instance : IsFiniteMeasure angles := by
  unfold angles
  infer_instance

private theorem local_angle_integral (P : Matrix I I ℝ) (m : I → ℝ)
    (f : (I → ℝ) → ℝ) (i : I) (r d : ℕ) (R V t η F C : ℝ)
    (hP : P.PosSemidef) (hi : P i i ≤ C) (hR : 0 ≤ R) (hη : 0 ≤ η) (hF : 0 ≤ F)
    (hf : HasPolynomialJets f) (hgap : 2 * ‖m‖ + R + t ≤ V)
    (hsmall : ∀ a, ‖a‖ ≤ V → JetAt r f a η)
    (hlarge : ∀ a, JetAt r f a (F * (1 + ‖a‖) ^ d))
    (z : I → ℝ) (hz : ‖z‖ < R) :
    JetAt r (fun y => gaussianG0 P m f y i) z
      ((Real.pi / 2) * (η * (1 + C) + F * (1 + 2 * ‖m‖) ^ d * (1 + R) ^ d *
        (∫ ζ in {ζ | t < ‖ζ‖}, (1 + ‖ζ‖) ^ (d + 1) ∂gaussianCoords 0 P))) := by
  let ν := gaussianCoords (0 : I → ℝ) P
  let S : Set (I → ℝ) := {y | ‖y‖ < R}
  let E : Set (I → ℝ) := {ζ | t < ‖ζ‖}
  let H := F * (1 + 2 * ‖m‖) ^ d * (1 + R) ^ d
  let g (ζ : I → ℝ) := (1 + ‖ζ‖) ^ (d + 1)
  let q (ζ : I → ℝ) := η * |ζ i| + H * E.indicator g ζ
  let G (y : I → ℝ) (p : ℝ × (I → ℝ)) := p.2 i * f (gaussianAngle m y p.2 p.1)
  have hS : IsOpen S := isOpen_lt continuous_norm continuous_const
  have hE : MeasurableSet E := measurableSet_lt measurable_const continuous_norm.measurable
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hg : Integrable g ν := gaussian_power_integrable 0 P _
  have hcoord := coordinate_abs_moment P hP i hi
  have hq : Integrable q ν :=
    (hcoord.1.const_mul η).add ((hg.indicator hE).const_mul H)
  have hq0 (ζ : I → ℝ) : 0 ≤ q ζ := by
    dsimp [q]
    exact add_nonneg (mul_nonneg hη (abs_nonneg _))
      (mul_nonneg hH (indicator_nonneg (fun _ _ => by dsimp [g]; positivity) _))
  have hc : Continuous (Function.uncurry (fun (_ : ℝ) (ζ : I → ℝ) => ζ i)) :=
    (continuous_apply i).comp continuous_snd
  have hG (y : I → ℝ) (hy : y ∈ S) (p : ℝ × (I → ℝ)) :
      JetAt r (G · p) y (1 * q p.2) := by
    let L : (I → ℝ) →L[ℝ] (I → ℝ) := Real.cos p.1 • ContinuousLinearMap.id ℝ _
    let a := m - Real.cos p.1 • m + Real.sin p.1 • p.2
    have he : (fun y => gaussianAngle m y p.2 p.1) = fun y => a + L y := by
      rw [angle_point_affine]
      rfl
    have hL : ‖L‖ ≤ 1 := by
      dsimp [L]
      rw [norm_smul]
      exact (mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (norm_nonneg _)).trans
        (by simpa [Real.norm_eq_abs] using Real.abs_cos_le_one p.1)
    have hjet (b : ℝ) (hb : JetAt r f (gaussianAngle m y p.2 p.1) b) :
        JetAt r (G · p) y (|p.2 i| * b) := by
      rw [congrFun he y] at hb
      have h := (JetAt.affine L a hb).smul (p.2 i)
      rw [max_eq_left hL, one_pow, mul_one, Real.norm_eq_abs] at h
      simpa only [G, congrFun he, smul_eq_mul] using h
    by_cases hp : p.2 ∈ E
    · have h := hjet _ (hlarge _)
      refine h.mono ?_
      have harg := angle_norm_bound m y p.2 p.1
      have hy' : ‖y‖ ≤ R := le_of_lt hy
      rw [one_mul]
      dsimp only [q]
      rw [indicator_of_mem hp]
      calc
        _ ≤ (1 + ‖p.2‖) * (F * ((1 + 2 * ‖m‖) * (1 + R) * (1 + ‖p.2‖)) ^ d) := by
          have hn : |p.2 i| ≤ 1 + ‖p.2‖ :=
            (norm_le_pi_norm p.2 i).trans (le_add_of_nonneg_left zero_le_one)
          gcongr
          exact harg.trans (by gcongr)
        _ = H * g p.2 := by dsimp [H, g]; rw [mul_pow, mul_pow, pow_succ]; ring
        _ ≤ _ := le_add_of_nonneg_left (mul_nonneg hη (abs_nonneg _))
    · have hp' : ‖p.2‖ ≤ t := le_of_not_gt hp
      have harg : ‖gaussianAngle m y p.2 p.1‖ ≤ V := by
        have hn := angle_norm_le m y p.2 p.1
        have hy' : ‖y‖ ≤ R := le_of_lt hy
        linarith
      refine (hjet η (hsmall _ harg)).mono ?_
      rw [one_mul]
      dsimp only [q]
      rw [indicator_of_notMem hp, mul_zero, add_zero, mul_comm]
  have h := integral_jet_le_of_growth (angles.prod ν) r G (fun _ => 1)
    (fun p : ℝ × (I → ℝ) => q p.2) hS continuous_const (hq.comp_snd angles)
    (fun p => hq0 p.2)
    (fun y _ => (hc.mul (hf.1.continuous.comp (angle_joint_continuous m y))).aestronglyMeasurable)
    hG hz
  have he : (fun y => ∫ p, G y p ∂angles.prod ν) = fun y => gaussianG0 P m f y i := by
    funext y
    have hI : Integrable (G y) (angles.prod ν) := by
      refine ((hg.const_mul (F * (1 + 2 * ‖m‖) ^ d * (1 + ‖y‖) ^ d)).comp_snd
        angles).mono'
        (hc.mul (hf.1.continuous.comp (angle_joint_continuous m y))).aestronglyMeasurable
        (ae_of_all _ fun p => ?_)
      have hb := angle_weight_bound hF
        (fun x => by simpa only [norm_iteratedFDeriv_zero] using
          (hlarge x).norm_le 0 (Nat.zero_le _))
        (w := fun (_ : ℝ) (ζ : I → ℝ) => ζ i)
        (fun _ ζ => angle_coord_weight_bound i ζ) m y p.2 p.1
      simpa only [G, g, smul_eq_mul, one_mul, Nat.add_comm, mul_assoc] using hb
    exact integral_prod _ hI
  have hprod : (∫ p : ℝ × (I → ℝ), q p.2 ∂angles.prod ν) =
      (Real.pi / 2) * ∫ ζ, q ζ ∂ν := by
    rw [integral_prod _ (hq.comp_snd angles)]
    change (∫ _ in Ioc 0 (Real.pi / 2), (∫ ζ, q ζ ∂ν)) = _
    rw [setIntegral_const, measureReal_def, Real.volume_Ioc, sub_zero,
      ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  rw [he, one_mul, hprod] at h
  refine h.mono (mul_le_mul_of_nonneg_left ?_ (by positivity))
  dsimp only [q]
  rw [integral_add (hcoord.1.const_mul η) ((hg.indicator hE).const_mul H),
    integral_const_mul, integral_const_mul, integral_indicator hE]
  exact add_le_add (mul_le_mul_of_nonneg_left hcoord.2 hη) le_rfl

private theorem absorb_tail (C : ℝ) (hC : 0 < C) (A e : ℕ) (s : ℝ)
    (hs : 1 ≤ s) (hs' : 8 * C * (A + 1) ≤ s) :
    Real.exp (A * s) * s ^ e * Real.exp (-(s ^ 2) / (4 * C)) ≤
      (e.factorial : ℝ) * Real.exp (-(1 / (8 * C)) * s ^ 2) := by
  have hs0 : 0 ≤ s := zero_le_one.trans hs
  have hfac : 0 < (e.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos e
  have hpow := (div_le_iff₀ hfac).mp (Real.pow_div_factorial_le_exp s hs0 e)
  have hsc : ((A : ℝ) + 1) * s ≤ s ^ 2 / (8 * C) := by
    apply (le_div_iff₀ (by positivity : 0 < 8 * C)).2
    nlinarith [mul_le_mul_of_nonneg_right hs' hs0]
  calc
    _ ≤ Real.exp (A * s) * (Real.exp s * e.factorial) * Real.exp (-(s ^ 2) / (4 * C)) := by
      gcongr
    _ = (e.factorial : ℝ) * Real.exp ((A + 1) * s - s ^ 2 / (4 * C)) := by
      rw [show (A + 1 : ℝ) * s - s ^ 2 / (4 * C) =
        A * s + s + (-(s ^ 2) / (4 * C)) by ring, Real.exp_add, Real.exp_add]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) hfac.le
      have hh : s ^ 2 / (8 * C) - s ^ 2 / (4 * C) = -(1 / (8 * C)) * s ^ 2 := by
        field_simp
        ring
      linarith

private theorem dimension_budget (B M : ℝ) (D q : ℕ) (s : ℝ) (n : ℕ)
    (hM : 0 < M) (hs : 1 ≤ s) (hq : 1 ≤ q) (hn : (n : ℝ) ≤ B * s ^ D) :
    M * (1 + (n : ℝ)) ^ q + 2 * n ≤
      (M + 2) * (1 + B) ^ q * s ^ (D * q) := by
  have hn' : 1 + (n : ℝ) ≤ (1 + B) * s ^ D := by
    rw [add_mul, one_mul]
    linarith [one_le_pow₀ hs (n := D)]
  have hp : (n : ℝ) ≤ (1 + (n : ℝ)) ^ q :=
    (le_add_of_nonneg_left zero_le_one).trans
      (le_self_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by omega : q ≠ 0))
  calc
    _ ≤ (M + 2) * (1 + (n : ℝ)) ^ q := by
      rw [add_mul]
      gcongr
    _ ≤ (M + 2) * ((1 + B) * s ^ D) ^ q := by gcongr
    _ = _ := by rw [mul_pow, pow_mul]; ring

omit [DecidableEq I] in
private theorem argument_budget (B u : ℝ) (N d A : ℕ) (hB : 0 < B) (huN : u ≤ N)
    (s : ℝ) (hs : 1 ≤ s) (m : I → ℝ) (hm : ‖m‖ ≤ B * s ^ (45 : ℕ)) :
    B * Real.exp (A * s) * (1 + 2 * ‖m‖) ^ d * (1 + 2 * s ^ u) ^ d ≤
      (B * (1 + 2 * B) ^ d * 3 ^ d) * Real.exp (A * s) * s ^ (45 * d + N * d) := by
  have hm' : 1 + 2 * ‖m‖ ≤ (1 + 2 * B) * s ^ (45 : ℕ) := by
    rw [add_mul, one_mul, mul_assoc]
    linarith [one_le_pow₀ hs (n := 45)]
  have hu' : s ^ u ≤ s ^ N := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hs huN
  have hz' : 1 + 2 * s ^ u ≤ 3 * s ^ N := by
    linarith [one_le_pow₀ hs (n := N)]
  calc
    _ ≤ B * Real.exp (A * s) * ((1 + 2 * B) * s ^ (45 : ℕ)) ^ d * (3 * s ^ N) ^ d := by
      gcongr
    _ = _ := by rw [mul_pow, mul_pow, pow_add, pow_mul, pow_mul]; ring

end SigmaModel.LiftGaussianWindow

namespace SigmaModel

open Bg Bg.Homotopy LiftFlatScore Tools LiftGaussianWindow

theorem LiftGaussianWindow.proof : LiftGaussianWindow.Stmt := by
  intro C B D A d r u v hC hB hu hv
  obtain ⟨a, ha, hgap⟩ := window_gap B u v hB hu hv
  obtain ⟨N, hN⟩ := exists_nat_ge u
  obtain ⟨M, hM, htail⟩ := sup_norm_tail_moment (d + 1) C hC
  let e₁ := 45 * d + N * d
  let e₂ := D * (2 * (d + 1))
  let e := e₁ + e₂
  let U : ℝ := B * (1 + 2 * B) ^ d * 3 ^ d
  let W : ℝ := (M + 2) * (1 + B) ^ (2 * (d + 1))
  let T := U * W * (e.factorial : ℝ)
  let δ := 1 / (8 * C)
  let K := (Real.pi / 2) * (1 + C + T)
  have hU : 0 < U := by dsimp [U]; positivity
  have hW : 0 < W := by dsimp [W]; positivity
  have hT : 0 < T := by dsimp [T]; positivity
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K, δ, hK, hδ, max a (8 * C * (A + 1)),
    ha.trans_le (le_max_left _ _), ?_⟩
  intro I _ _ s η P m f hs hη hP hdiag hcard hm hf hlarge hsmall i
  have hsa : a ≤ s := (le_max_left _ _).trans hs
  have hs1 : 1 ≤ s := ha.le.trans hsa
  have hs0 : 0 < s := zero_lt_one.trans_le hs1
  let F := B * Real.exp (A * s)
  let R := 2 * s ^ u
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hR : 0 < R := by dsimp [R]; positivity
  have hfit : 2 * ‖m‖ + R + s ≤ s ^ v := by
    dsimp [R]
    linarith [hgap s hsa]
  let J := ∫ ζ in {ζ | s < ‖ζ‖}, (1 + ‖ζ‖) ^ (d + 1) ∂gaussianCoords 0 P
  have hJ : 0 ≤ J := integral_nonneg fun _ => by positivity
  have hmoment : J ≤ W * s ^ e₂ * Real.exp (-(s ^ 2) / (4 * C)) := by
    refine (htail P s hP.posSemidef hs0.le hdiag).trans ?_
    exact mul_le_mul_of_nonneg_right
      (dimension_budget B M D (2 * (d + 1)) s (Fintype.card I)
        hM hs1 (by omega) hcard) (Real.exp_nonneg _)
  have harg : F * (1 + 2 * ‖m‖) ^ d * (1 + R) ^ d ≤ U * Real.exp (A * s) * s ^ e₁ :=
    argument_budget B u N d A hB hN s hs1 m hm
  have hterm : F * (1 + 2 * ‖m‖) ^ d * (1 + R) ^ d * J ≤ T * Real.exp (-δ * s ^ 2) := by
    calc
      _ ≤ (U * Real.exp (A * s) * s ^ e₁) *
          (W * s ^ e₂ * Real.exp (-(s ^ 2) / (4 * C))) :=
        mul_le_mul harg hmoment hJ (by positivity)
      _ = (U * W) * (Real.exp (A * s) * s ^ e * Real.exp (-(s ^ 2) / (4 * C))) := by
        rw [show e = e₁ + e₂ from rfl, pow_add]
        ring
      _ ≤ (U * W) * ((e.factorial : ℝ) * Real.exp (-δ * s ^ 2)) :=
        mul_le_mul_of_nonneg_left (absorb_tail C hC A e s hs1
          ((le_max_right _ _).trans hs)) (by positivity)
      _ = _ := by dsimp [T]; ring
  have hjets (z : I → ℝ) (hz : ‖z‖ ≤ s ^ u) :
      JetAt r (fun y => gaussianG0 P m f y i) z (K * η + K * Real.exp (-δ * s ^ 2)) := by
    have hz' : ‖z‖ < R := by dsimp [R]; linarith [Real.rpow_pos_of_pos hs0 u]
    have h := local_angle_integral P m f i r d R (s ^ v) s η F C hP.posSemidef
      (hdiag i) hR.le hη hF hf hfit
      (fun y hy => ⟨(hf.1.of_le (by simp)).contDiffAt,
        fun k hk => hsmall.2 k hk y hy⟩)
      (fun y => ⟨(hf.1.of_le (by simp)).contDiffAt, fun k hk => hlarge k hk y⟩) z hz'
    refine h.mono ?_
    have hbound := mul_le_mul_of_nonneg_left
      (add_le_add (le_refl (η * (1 + C))) hterm) (by positivity : 0 ≤ Real.pi / 2)
    refine hbound.trans ?_
    dsimp only [K]
    have hηT : 0 ≤ T * η := mul_nonneg hT.le hη
    have hCexp : 0 ≤ (1 + C) * Real.exp (-δ * s ^ 2) := by positivity
    nlinarith [mul_nonneg (show 0 ≤ Real.pi / 2 by positivity) hηT,
      mul_nonneg (show 0 ≤ Real.pi / 2 by positivity) hCexp]
  exact ⟨fun z hz => (hjets z hz).smooth.contDiffWithinAt,
    fun k hk z hz => (hjets z hz).norm_le k hk⟩

end SigmaModel
