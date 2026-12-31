module

public import SigmaModel.Proofs.Lift.InverseError.Scalar
public import SigmaModel.Proofs.Lift.InverseError.ParamData
public import SigmaModel.Proofs.Lift.InverseError.ParamSeries
public import SigmaModel.Proofs.Lift.InverseError.Interpolation

/-!
# LiftInverseScalarParamError
L3923, L3944–L3948, L3965–L3981 and L4052–L4056.
The scalar series gives the residual pointwise. The joint two-jet bounds
and the scalar estimate at higher accuracy then give the parameter derivative.
-/

public section

namespace SigmaModel

open Bg LiftFlatScore LiftInverseError MeasureTheory ProbabilityTheory Filter Set Metric Finset
open scoped Matrix Matrix.Norms.Elementwise

namespace LiftInverseError

private theorem slice_jets {I Y : Type} [Fintype I] [Fintype Y]
    (f : ((Y → ℝ) × (I → ℝ)) → ℝ) (w : Y → ℝ) (r : ℕ) (B : ℝ) (a : ℕ)
    (hf : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) f)
    (h : ∀ j ≤ r, ∀ z, ‖iteratedFDeriv ℝ j f (w,z)‖ ≤ B * (1 + ‖z‖) ^ a) :
    ∀ j ≤ r, ∀ z, ‖iteratedFDeriv ℝ j (fun z => f (w,z)) z‖ ≤ B * (1 + ‖z‖) ^ a := by
  let L := ContinuousLinearMap.inr ℝ (Y → ℝ) (I → ℝ)
  intro j hj z
  have hn : ‖L‖ ≤ 1 := ContinuousLinearMap.norm_inr_le_one ..
  have hh : LiftFlatScore.JetAt r f (w,z) (B * (1 + ‖z‖) ^ a) :=
    ⟨hf.contDiffAt.of_le (by simp), fun j hj => h j hj z⟩
  have ha := LiftFlatScore.JetAt.affine L (w, 0) (by simpa [L] using hh :
    LiftFlatScore.JetAt r f ((w,0) + L z) _)
  rw [max_eq_left hn, one_pow, mul_one] at ha
  simpa [L] using ha.norm_le j hj

/-- The joint perturbation iterate agrees with the scalar one at every fixed output. -/
private theorem param_iterate_slice {I E : Type} [Fintype I] [DecidableEq I]
    (P : E → Matrix I I ℝ) (m : E → I → ℝ)
    (W f : E × (I → ℝ) → ℝ) (J : ℕ) (w : E) :
    let G := fun g (p : E × (I → ℝ)) i =>
      gaussianG0 (P p.1) (m p.1) (fun z => g (p.1,z)) p.2 i
    let T := fun g p => -(∑ i, coordDeriv i (fun z => W (p.1,z)) p.2 * G g p i)
    (fun z => (T^[J] f) (w,z)) =
      (spinInverseStep (P w) (m w) (fun z => W (w,z)))^[J] (fun z => f (w,z)) := by
  intro G T
  induction J with
  | zero => rfl
  | succ J ih =>
    funext z
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    change -(∑ i, coordDeriv i (fun z => W (w,z)) z *
      gaussianG0 (P w) (m w) (fun z => (T^[J] f) (w,z)) z i) = _
    rw [ih]
    rfl

private theorem param_series_identity {I E : Type} [Fintype I] [DecidableEq I]
    (H : E → Matrix I I ℝ) (linear : E → I → ℝ) (W f : E × (I → ℝ) → ℝ)
    (P : E → Matrix I I ℝ) (J : ℕ) (w : E) (z : I → ℝ)
    (hP : (P w).PosDef) (hW : HasPolynomialJets (fun z => W (w,z)))
    (hf : HasPolynomialJets (fun z => f (w,z))) :
    let m := fun w => liftGaussianMean (P w) (linear w)
    let G := fun g (p : E × (I → ℝ)) i =>
      gaussianG0 (P p.1) (m p.1) (fun z => g (p.1,z)) p.2 i
    let T := fun g p => -(∑ i, coordDeriv i (fun z => W (p.1,z)) p.2 * G g p i)
    let U := fun p i => ∑ k ∈ range (J + 1), G (T^[k] f) p i
    let S := liftInverseScalar (P w) (m w) (fun z => W (w,z)) (fun z => f (w,z)) J
    let score := fun z i => (H w *ᵥ z) i + linear w i + coordDeriv i (fun z => W (w,z)) z
    f (w,z) - coordDiv score S z -
      liftInverseMean (P w) (m w) (fun z => W (w,z)) (fun z => f (w,z)) J =
      (T^[J+1] f) (w,z) - ∑ i, ((H w - (P w)⁻¹) *ᵥ z) i * U (w,z) i := by
  intro m G T U S score
  have hslice (k : ℕ) := param_iterate_slice P m W f k w
  have hU (i : I) : U (w,z) i = S z i := by
    dsimp only [U, S, liftInverseScalar, spinInverse]
    refine sum_congr rfl fun k _ => ?_
    change gaussianG0 (P w) (m w) (fun z => (T^[k] f) (w,z)) z i = _
    rw [hslice k]
  have hoff : H w *ᵥ z + linear w - gaussianScore (m w) (P w) z =
      (H w - (P w)⁻¹) *ᵥ z := by
    rw [gaussianScore, show m w = -(P w *ᵥ linear w) from rfl, sub_neg_eq_add,
      Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hP.det_pos.ne'.isUnit,
      Matrix.one_mulVec, Matrix.sub_mulVec]
    abel
  have hoff' (i : I) : (H w *ᵥ z + linear w) i - gaussianScore (m w) (P w) z i =
      ((H w - (P w)⁻¹) *ᵥ z) i := congrFun hoff i
  have he := (LiftScalarSeries.proof (P w) (H w) (m w) (linear w)
    (fun z => W (w,z)) (fun z => f (w,z)) J hP hW hf).2.2 z
  simp only [hoff'] at he
  change f (w,z) - coordDiv (fun z i => (H w *ᵥ z + linear w) i +
    coordDeriv i (fun z => W (w,z)) z) S z - _ = _
  rw [he, ← congrFun (hslice (J + 1)) z]
  simp only [hU, S]
  ring

/-- On the input window all fixed polynomial losses in the joint series fit in a
single logarithmic power. -/
private theorem residual_growth_at {I E : Type} [Fintype I] [DecidableEq I]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F K L s B : ℝ) (a D e₁ e₂ Z : ℕ) (hF : 0 ≤ F) (hK : 0 ≤ K)
    (hL : 0 ≤ L) (hs : 1 ≤ s) (hB : 0 ≤ B) (hcard : (Fintype.card I : ℝ) ≤ B * s ^ D)
    (p : E × (I → ℝ)) (hz : ‖p.2‖ ≤ s ^ Z)
    (g : E × (I → ℝ) → ℝ) (U Q : E × (I → ℝ) → I → ℝ)
    (hg : LiftFlatScore.JetAt 2 g p (K * F * s ^ e₁ * (1 + ‖p.2‖) ^ a))
    (hU : ∀ i, LiftFlatScore.JetAt 2 (fun p => U p i) p
      (K * F * s ^ e₁ * (1 + ‖p.2‖) ^ a))
    (hQ : ∀ i, LiftFlatScore.JetAt 2 (fun p => Q p i) p (L * s ^ e₂ * (1 + ‖p.2‖))) :
    LiftFlatScore.JetAt 2 (fun y => g y - ∑ i, Q y i * U y i) p
      ((K * 2 ^ a + 4 * B * L * K * 2 ^ (a + 1)) * F *
        s ^ (e₁ + e₂ + D + Z * (a + 1))) := by
  have hz' : 1 + ‖p.2‖ ≤ 2 * s ^ Z := by linarith [one_le_pow₀ (n := Z) hs]
  have hprod (i : I) := (hQ i).mul (hU i)
  have hsum := LiftFlatScore.JetAt.sum univ (fun i _ => hprod i)
  refine (hg.sub hsum).mono ?_
  rw [sum_const, card_univ, nsmul_eq_mul]
  calc
    _ ≤ K * F * s ^ e₁ * (2 * s ^ Z) ^ a +
        (B * s ^ D) * (2 ^ (2 : ℕ) * (L * s ^ e₂ * (2 * s ^ Z)) *
          (K * F * s ^ e₁ * (2 * s ^ Z) ^ a)) := by gcongr
    _ = (K * 2 ^ a) * F * s ^ (e₁ + Z * a) +
        (4 * B * L * K * 2 ^ (a + 1)) * F * s ^ (e₁ + e₂ + D + Z * (a + 1)) := by
      simp only [mul_pow, pow_mul, pow_add, Nat.mul_add, Nat.mul_one]
      ring
    _ ≤ _ := by
      rw [add_mul, add_mul]
      gcongr <;> omega

private theorem closed_zero_jet {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (R Z C : ℝ) (hR : 0 < R) (hZ : 0 < Z)
    (hC : 0 ≤ C) (f : E × F → ℝ)
    (h : EqOn f (fun _ => 0) (closedBall 0 R ×ˢ closedBall 0 Z)) :
    LiftJetLe 1 (closedBall 0 R ×ˢ closedBall 0 Z) C f := by
  let U := closedBall (0 : E) R ×ˢ closedBall (0 : F) Z
  have hcl : IsClosed U := isClosed_closedBall.prod isClosed_closedBall
  have hc : Convex ℝ U := (convex_closedBall _ _).prod (convex_closedBall _ _)
  have hne : (interior U).Nonempty := by
    rw [interior_prod_eq]
    exact ⟨(0,0), interior_mono ball_subset_closedBall
      (by rw [isOpen_ball.interior_eq]; exact mem_ball_self hR),
      interior_mono ball_subset_closedBall
      (by rw [isOpen_ball.interior_eq]; exact mem_ball_self hZ)⟩
  have hf : ContDiffOn ℝ 1 f U := contDiffOn_const.congr (fun x hx => h hx)
  refine ⟨hf, fun j hj x hx => ?_⟩
  refine (LiftGaussianCompareAnalysis.norm_iteratedFDeriv_le_within hcl hc hne hf hx hj).trans ?_
  rw [iteratedFDerivWithin_congr h hx j]
  cases j with
  | zero => simpa [norm_iteratedFDerivWithin_zero] using hC
  | succ j => simpa [iteratedFDerivWithin_succ_const] using hC

end LiftInverseError

theorem LiftInverseScalarParamError.proof : LiftInverseScalarParamError.Stmt := by
  intro c C B D d A a u v M hc hcC hB hu huv hM
  let M' := 2 * M + A + 2
  obtain ⟨J₀, hscalar⟩ := LiftInverseScalarError.proof c C B D d A a u v M'
    hc hcC hB hu huv (by dsimp [M']; positivity)
  obtain ⟨L, e, hL, hBL, hdata⟩ := moderate_param_data c C B D d hc hcC hB
  obtain ⟨Z, hZ⟩ := exists_nat_ge u
  refine ⟨J₀, ?_⟩
  intro J hJ
  obtain ⟨K₀, b₁, hK₀, hb₁, hsc⟩ := hscalar J hJ
  obtain ⟨K₁, e₁, hK₁, hseries⟩ := param_series_growth L D e d a J hL
  let N := e₁ + e + D + Z * (a + 1)
  let K₂ := (K₁ * 2 ^ a + 4 * B * L * K₁ * 2 ^ (a + 1)) * B
  have hK₂ : 0 < K₂ := by dsimp [K₂]; positivity
  have hev : ∀ᶠ b : ℝ in atTop, Real.log b ^ N ≤ b ∧ max B (Real.exp 2) ≤ b := by
    filter_upwards [LocScore.logPower_eventually_le (N : ℝ) (a := 1) zero_lt_one zero_lt_one,
      eventually_ge_atTop (max B (Real.exp 2))] with b h₁ h₂
    exact ⟨by simpa only [Real.rpow_natCast, Real.rpow_one, one_mul] using h₁, h₂⟩
  obtain ⟨b₂, hb₂⟩ := eventually_atTop.mp hev
  let K := 5 * K₀ + 5 * K₂
  refine ⟨K, max b₁ b₂, by dsimp [K]; positivity, hb₁.trans_le (le_max_left _ _), ?_⟩
  intro I Y _ _ _ _ b H linear W f hb s Mbox Zbox Ww fw Gscore hDat hHs hLs hWs hfs
    hHj hLj hWj hpoly hf P m Dscore S
  obtain ⟨hlog, hbB⟩ := hb₂ b ((le_max_right _ _).trans hb)
  have hbpos : 0 < b := (Real.exp_pos 2).trans_le ((le_max_right _ _).trans hbB)
  have hs : 1 ≤ s := by
    have hh := Real.strictMonoOn_log.monotoneOn (Real.exp_pos 2) hbpos
      ((le_max_right _ _).trans hbB)
    rw [Real.log_exp] at hh
    dsimp [s]
    linarith
  have hbge : 1 ≤ b := (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 2)).trans
    ((le_max_right _ _).trans hbB)
  let Bbox := closedBall (0 : Y → ℝ) (s ^ 45)
  let Xbox := Bbox ×ˢ closedBall (0 : I → ℝ) (s ^ u)
  have hMbox : Bbox = Mbox := by ext w; simp [Bbox, Mbox, mem_closedBall, dist_zero_right]
  have hZbox : Xbox = Zbox := by
    ext p
    simp [Xbox, Zbox, hMbox, mem_closedBall, dist_zero_right]
  have h0 : (0 : Y → ℝ) ∈ Mbox := by simp [Mbox]; positivity
  have hcard := (hDat 0 h0).2.1
  have hP (w : Y → ℝ) (hw : w ∈ Mbox) : (P w).PosDef :=
    (LiftGaussian.proof c C hc hcC (H w) s (hDat w hw).1).1
  let G := fun (g : ((Y → ℝ) × (I → ℝ)) → ℝ) (p : (Y → ℝ) × (I → ℝ)) i =>
    gaussianG0 (P p.1) (m p.1) (fun z => g (p.1,z)) p.2 i
  let T := fun (g : ((Y → ℝ) × (I → ℝ)) → ℝ) p => -(∑ i, Gscore i p * G g p i)
  let U := fun p i => ∑ k ∈ range (J + 1), G (T^[k] f) p i
  let Q := fun (p : (Y → ℝ) × (I → ℝ)) i => ((H p.1 - (P p.1)⁻¹) *ᵥ p.2) i
  let res := fun (p : (Y → ℝ) × (I → ℝ)) => f p - coordDiv (Dscore p.1) (S p.1) p.2 -
    liftInverseMean (P p.1) (m p.1) (Ww p.1) (fw p.1) J
  let approx := fun (p : (Y → ℝ) × (I → ℝ)) => (T^[J+1] f) p - ∑ i, Q p i * U p i
  have heq : EqOn res approx (Bbox ×ˢ Set.univ) := by
    intro p hp
    have hw : p.1 ∈ Mbox := hMbox ▸ hp.1
    exact param_series_identity H linear W f P J p.1 p.2 (hP p.1 hw)
      (hDat p.1 hw).2.2.2.1 (hpoly p.1 hw)
  rw [← hZbox]
  by_cases hI : Nonempty I
  · let _ := hI
    have hη : 0 ≤ B * b⁻¹ := by positivity
    have hη1 : B * b⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one hbpos]
      exact (le_max_left _ _).trans hbB
    let RF := fun w => polynomialSample s C (H w)
    have hH₂ (w : Y → ℝ) (hw : w ∈ Bbox) :
        LiftFlatScore.JetAt 2 H w (B * s ^ d) :=
      ⟨hHs.contDiffAt.of_le (by simp), fun j hj => hHj.2 j (by omega) w (hMbox ▸ hw)⟩
    have hL₂ (w : Y → ℝ) (hw : w ∈ Bbox) :
        LiftFlatScore.JetAt 2 linear w (B * s ^ d) :=
      ⟨hLs.contDiffAt.of_le (by simp), fun j hj => hLj.2 j (by omega) w (hMbox ▸ hw)⟩
    have hD (w : Y → ℝ) (hw : w ∈ Bbox) := hdata s H linear w hs hcard
      (hDat w (hMbox ▸ hw)).1 (hH₂ w hw) (hL₂ w hw)
    have hmj (w : Y → ℝ) (hw : w ∈ Bbox) :
        LiftFlatScore.JetAt 2 m w (L * s ^ e) := (hD w hw).1
    have hRj (w : Y → ℝ) (hw : w ∈ Bbox) :
        LiftFlatScore.JetAt 2 RF w (L * s ^ e) := (hD w hw).2.1
    have hQj (w : Y → ℝ) (hw : w ∈ Bbox) (z : I → ℝ) (i : I) :
        LiftFlatScore.JetAt 2 (fun p => Q p i) (w,z) (L * s ^ e * (1 + ‖z‖)) :=
      (hD w hw).2.2 z i
    have hLaw (w : Y → ℝ) (hw : w ∈ Bbox) :=
      polynomialSample_law hc hcC s (H w) (hDat w (hMbox ▸ hw)).1
    have hBne : (interior Bbox).Nonempty :=
      ⟨0, interior_mono ball_subset_closedBall
        (by rw [isOpen_ball.interior_eq]; exact mem_ball_self (by positivity))⟩
    have hGscore (i : I) : ContDiffOn ℝ 1 (Gscore i) (Bbox ×ˢ Set.univ) :=
      ((hWj i).1.of_le (by norm_num)).mono (fun p hp => hMbox ▸ hp.1)
    have hG₂ (i : I) (w : Y → ℝ) (hw : w ∈ interior Bbox) (z : I → ℝ) :
        LiftFlatScore.JetAt 2 (Gscore i) (w,z) (B * b⁻¹ * s ^ d) := by
      have hnh := (isOpen_interior.preimage continuous_fst).mem_nhds
        (show (w,z) ∈ Prod.fst ⁻¹' interior Bbox from hw)
      have hnh' : {p : (Y → ℝ) × (I → ℝ) | p.1 ∈ Mbox} ∈ nhds (w,z) := by
        refine Filter.mem_of_superset hnh fun p hp => ?_
        have hpb : p.1 ∈ Bbox := interior_subset (show p.1 ∈ interior Bbox from hp)
        exact hMbox ▸ hpb
      have hwB : w ∈ Bbox := interior_subset hw
      refine ⟨((hWj i).1.contDiffAt hnh').of_le (by norm_num), ?_⟩
      exact fun j hj => (hWj i).2 j (by omega) (w,z) (hMbox ▸ hwB)
    have hf₂ (w : Y → ℝ) (hw : w ∈ Bbox) (z : I → ℝ) :
        LiftFlatScore.JetAt 2 f (w,z) (B * b ^ A * (1 + ‖z‖) ^ a) :=
      ⟨hfs.contDiffAt.of_le (by simp), fun j hj => hf j (by omega) w (hMbox ▸ hw) z⟩
    have hS := hseries s (B * b ^ A) (B * b⁻¹) (s ^ 45) Bbox P m RF
      (fun p i => Gscore i p) f hs (by positivity) hη hη1 isClosed_closedBall
      (convex_closedBall _ _) hBne
      (fun w hw => by simpa [Bbox, mem_closedBall, dist_zero_right] using hw)
      (hcard.trans (mul_le_mul_of_nonneg_right hBL (by positivity))) hLaw
      (fun w hw => ((hmj w hw).smooth.of_le (by norm_num)).contDiffWithinAt)
      (fun w hw => ((hRj w hw).smooth.of_le (by norm_num)).contDiffWithinAt)
      (fun w hw => hmj w (interior_subset hw))
      (fun w hw => hRj w (interior_subset hw)) hGscore (hfs.of_le (by simp)).contDiffOn hG₂
      (fun w hw z => hf₂ w (interior_subset hw) z)
    have hReg : ContDiffOn ℝ 1 approx (Bbox ×ˢ Set.univ) := by
      refine hS.1.sub (ContDiffOn.sum (fun i _ => ?_))
      have hQc : ContDiffOn ℝ 1 (fun p => Q p i) (Bbox ×ˢ Set.univ) :=
        fun p hp => ((hQj p.1 hp.1 p.2 i).smooth.of_le
          (by norm_num)).contDiffWithinAt
      exact hQc.mul (hS.2.1 i)
    have hV (p : (Y → ℝ) × (I → ℝ)) (hp : p ∈ Xbox) : |res p| ≤ K₀ * b ^ (-M') := by
      have hp' : p.1 ∈ Mbox := hMbox ▸ hp.1
      have hslice := slice_jets f p.1 4 (B * b ^ A) a hfs
        (fun j hj z => hf j hj p.1 hp' z)
      have h := hsc b (H p.1) (linear p.1) (Ww p.1) (fw p.1)
        ((le_max_left _ _).trans hb) (hDat p.1 hp') (hpoly p.1 hp') hslice
      have hz : ‖p.2‖ ≤ s ^ u := by simpa [mem_closedBall, dist_zero_right] using hp.2
      simpa [res, norm_iteratedFDeriv_zero, Real.norm_eq_abs] using h.2 0 (by decide) p.2 hz
    have hmoderate (p : (Y → ℝ) × (I → ℝ)) (hp : p ∈ interior Xbox) :
        LiftFlatScore.JetAt 2 approx p (K₂ * b ^ (A + 1)) := by
      have hp' : p ∈ interior Bbox ×ˢ interior (closedBall (0 : I → ℝ) (s ^ u)) := by
        rwa [← interior_prod_eq]
      have hz : ‖p.2‖ ≤ s ^ Z := by
        have hx : p.2 ∈ closedBall (0 : I → ℝ) (s ^ u) := interior_subset hp'.2
        have hz' : ‖p.2‖ ≤ s ^ u := by simpa [mem_closedBall, dist_zero_right] using hx
        exact hz'.trans (by rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hs hZ)
      have hh := hS.2.2 p hp'.1
      refine (residual_growth_at _ K₁ L s B a D e₁ e Z (by positivity) hK₁.le
        (by linarith) hs hB.le hcard p hz _ _ Q hh.1 hh.2
        (hQj p.1 (interior_subset hp'.1) p.2)).mono ?_
      calc
        _ = K₂ * b ^ A * s ^ N := by dsimp only [K₂, N]; ring
        _ ≤ K₂ * b ^ A * b := mul_le_mul_of_nonneg_left hlog (by positivity)
        _ = _ := by rw [pow_succ]; ring
    have hRegR : ContDiffOn ℝ 1 res Xbox :=
      (hReg.mono (fun p hp => ⟨hp.1, mem_univ _⟩)).congr
        (fun p hp => heq (show p ∈ Bbox ×ˢ Set.univ from ⟨hp.1, mem_univ _⟩))
    let t := b ^ (-(M + A + 2 : ℝ))
    have ht : 0 < t := by dsimp [t]; positivity
    have ht1 : t < 1 := by
      dsimp [t]
      exact Real.rpow_lt_one_of_one_lt_of_neg
        (by linarith [Real.exp_pos 1, Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 2),
          (le_max_right B (Real.exp 2)).trans hbB]) (neg_lt_zero.mpr (by positivity))
    have hmodR (p : (Y → ℝ) × (I → ℝ)) (hp : p ∈ interior Xbox) :
        LiftFlatScore.JetAt 2 res p (K₂ * b ^ (A + 1)) :=
      (hmoderate p hp).congr (Filter.mem_of_superset
        (mem_interior_iff_mem_nhds.mp hp) (fun q hq => heq ⟨hq.1, mem_univ _⟩))
    have hderR := derivative_on_closed_product (one_le_pow₀ (n := 45) hs)
      (Real.one_le_rpow hs (by linarith)) res (K₀ * b ^ (-M')) (K₂ * b ^ (A + 1)) t
      (by positivity) (by positivity) ht ht1 hRegR hV
      (fun p hp => (hmodR p hp).smooth) (fun p hp => (hmodR p hp).norm_le 2 le_rfl)
    refine ⟨hRegR, ?_⟩
    intro j hj p hp
    have hvalScale : b ^ (-M') ≤ b ^ (-M) :=
      Real.rpow_le_rpow_of_exponent_le hbge (by dsimp [M']; linarith)
    cases j with
    | zero =>
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
      exact (hV p hp).trans ((mul_le_mul_of_nonneg_left hvalScale hK₀.le).trans
        (mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) (by positivity)))
    | succ j =>
      have hj0 : j = 0 := by omega
      subst j
      rw [norm_iteratedFDeriv_one]
      refine (hderR p hp).trans ?_
      have hscale₁ : b ^ (-M') / t = b ^ (-M) := by
        dsimp [t, M']
        rw [← Real.rpow_sub hbpos]
        congr 1
        ring
      have hscale₂ : b ^ (A + 1) * t ≤ b ^ (-M) := by
        dsimp [t]
        rw [← Real.rpow_natCast, ← Real.rpow_add hbpos]
        exact Real.rpow_le_rpow_of_exponent_le hbge (by push_cast; linarith)
      calc
        _ = 4 * K₀ * (b ^ (-M') / t) + 5 * K₂ * (b ^ (A + 1) * t) := by ring
        _ ≤ _ := by
          rw [hscale₁]
          dsimp [K]
          have hh := mul_le_mul_of_nonneg_left hscale₂ (show 0 ≤ 5 * K₂ by positivity)
          nlinarith [hh, mul_nonneg hK₀.le (Real.rpow_nonneg hbpos.le (-M))]
  · have : IsEmpty I := not_nonempty_iff.mp hI
    have hzero : EqOn res (fun _ => 0) Xbox := by
      intro p hp
      rw [heq ⟨hp.1, mem_univ _⟩]
      change (T^[J+1] f) p - ∑ i, Q p i * U p i = 0
      rw [Function.iterate_succ_apply']
      simp [T]
    exact closed_zero_jet (s ^ 45) (s ^ u) (K * b ^ (-M)) (by positivity)
      (Real.rpow_pos_of_pos (by linarith) _) (by dsimp [K]; positivity) res hzero

end SigmaModel

