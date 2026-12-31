module

public import SigmaModel.Proofs.Pin.Growth.History
public import SigmaModel.Proofs.Pin.Vertical.SupNorm

/-! The final growth bound on a fixed history, L4679–L4682. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal Matrix

namespace SigmaModel.PinGrowthProof

noncomputable def iterationConstant (B M : ℝ) : ℝ :=
  let K₁ := B*M+1+2*B*M
  let K₂ := 2*B*M*(2*(B+K₁)+2*B*M)+B*M^2+1+B
  1+2*K₁+B+B*K₂

noncomputable def finalConstant (B M S : ℝ) : ℝ :=
  let K := iterationConstant B M
  let C := 10*K+4*K^3
  1+C*S+(1+3*M)*(C*Real.exp (C*S))

theorem finalConstant_pos {B M S : ℝ} (hB : 1 ≤ B) (hM : 1 ≤ M) (hS : 0 ≤ S) :
    0 < finalConstant B M S := by
  unfold finalConstant iterationConstant
  have : 0 ≤ B := by linarith
  have : 0 ≤ M := by linarith
  positivity

variable {n L J : ℕ} [NeZero L] {X : TorusChain} {R : PinRun n L}
  {k : Fin (J+1)} {A : X.LocHistory J n → LiftLabel (X.Grp k) n → ℝ}
  {p : ℝ} {Cfree : ℕ → Lattice → Lattice → ℝ} {rate B M : ℝ}

/-- The free rows and the reciprocal scale budget for the fixed run. -/
structure GrowthInputs (R : PinRun n L) (X : TorusChain) (k : Fin (J+1))
    (A : X.LocHistory J n → LiftLabel (X.Grp k) n → ℝ)
    (Cfree : ℕ → Lattice → Lattice → ℝ) (bB : ℕ → ℝ) (p rate B M S : ℝ) : Prop where
  history : HistoryInputs R X k A Cfree p rate B M
  rows : ∀ i m, i+m ≤ k.val → ∀ x, ∑ y, |X.liftPred R.grid Cfree i m x y| ≤ B
  gradRows : ∀ i < k.val, ∃ P : Matrix (EdgeOf (X.Grp i)) (EdgeOf (X.Grp (i+1))) ℝ,
    X.liftGradPred R.grid Cfree i 1 = P * Matrix.of (gradKer (X.per (i+1)).step) ∧
      ∀ e, ∑ y, |P e y| ≤ 1/2
  ratio : ∀ i ≤ k.val, 1 ≤ bB i / bB k
  bRatio : ∀ i < k.val, bB i ≤ 2 * R.strength i
  budget : ∀ i ≤ k.val, ∑ j ∈ Finset.Ico i k.val, spinNoise (R.strength j)^2 ≤
    S*(1+Real.log (bB i / bB k))
  mixed : ∀ (i : Fin J), i.val < k.val →
    let μ := R.law X J
    let H := fieldPeak (μ := μ) (p := p) (fields R X k A) k (i.val+1)
    ENNReal.ofReal (R.strength i) *
      pinSup μ p (fun (z : X.Grp i × X.Grp i) q => pinBlock (R.tensor X k A i q) z.1 z.2) ≤
      ENNReal.ofReal M * H ∧
    pinSup μ p (fun (z : X.Grp i × X.Grp i) q =>
      pinBlock (R.atLevel X k A i q).2 z.1 z.2) ≤
      ENNReal.ofReal (M*(1+Real.log (bB i / bB k))) * H

private theorem gradient_step (H : HistoryInputs R X k A Cfree p rate B M)
    (hp : 2 ≤ p) (i : Fin J)
    (hi : i.val < k.val) (hB : 1 ≤ B) (hM : 1 ≤ M)
    (hFactor : ∃ P : Matrix (EdgeOf (X.Grp i)) (EdgeOf (X.Grp (i.val+1))) ℝ,
      X.liftGradPred R.grid Cfree i 1 = P * Matrix.of (gradKer (X.per (i.val+1)).step) ∧
      ∀ e, ∑ y, |P e y| ≤ 1/2) :
    gradient (R := R) (X := X) (k := k) (A := A) (p := p) i ≤
      gradient (R := R) (X := X) (k := k) (A := A) (p := p) (i.val+1)/2 +
      iterationConstant B M * spinNoise (R.strength i) *
        peak (R := R) (X := X) (k := k) (A := A) (p := p) (i.val+1) := by
  let μ := R.law X J
  let f := fields R X k A
  let v := liftKernelAct (X.liftPred R.grid Cfree i 1) (f (i.val+1))
  let e := f i.val - v
  let H₀ := peak (R := R) (X := X) (k := k) (A := A) (p := p) (i.val+1)
  let g := spinNoise (R.strength i)
  let K₁ := B*M+1+2*B*M
  obtain ⟨P,hP,hrows⟩ := hFactor
  have hp₁ : 1 ≤ p := by linarith
  have hs := (history_square H hp hB hM i hi).1
  have he : pinSup μ p e ≤ ENNReal.ofReal (K₁*g*H₀) := hs
  have hd := prediction_gradient (μ := μ) (p := p) i.val (f (i.val+1)) hp₁ P hP hrows
  have hde := error_gradient (μ := μ) (p := p) (X.per i).step e hp₁
  have hEq : liftSpatialGrad (X.per i).step (f i.val) = fun x q =>
      liftSpatialGrad (X.per i).step v x q + liftSpatialGrad (X.per i).step e x q := by
    funext x q
    dsimp [e, liftSpatialGrad]
    abel
  have h := pinSup_add_le μ p hp₁ (liftSpatialGrad (X.per i).step v)
    (liftSpatialGrad (X.per i).step e)
  rw [← hEq] at h
  have hb := h.trans (add_le_add hd (hde.trans (mul_le_mul_right he 2)))
  have hfin := sup_ne_top (H.gradMem (show i.val+1 ≤ k.val by omega))
  have hb' := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin,
      ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top⟩) hb
  have hK : 0 ≤ K₁ := by dsimp [K₁]; positivity
  have hg : 0 ≤ g := by dsimp [g, spinNoise]; positivity
  have hH : 0 ≤ H₀ := by
    dsimp [H₀, peak]
    exact ENNReal.toReal_nonneg
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin)
      (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top), ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num : 0 ≤ (1:ℝ)/2),
    ENNReal.toReal_ofReal (by positivity : 0 ≤ K₁*g*H₀)] at hb'
  change gradient (R := R) (X := X) (k := k) (A := A) (p := p) i.val ≤
    1/2 * gradient (R := R) (X := X) (k := k) (A := A) (p := p) (i.val+1) +
      (2:ℝ≥0∞).toReal * (K₁*g*H₀) at hb'
  have hK' : 2*K₁ ≤ iterationConstant B M := by
    unfold iterationConstant K₁
    have : 0 ≤ B := by linarith
    have : 0 ≤ M := by linarith
    have h : 0 ≤ B*(2*B*M*(2*(B+(B*M+1+2*B*M))+2*B*M)+B*M^2+1+B) := by positivity
    linarith
  norm_num at hb'
  exact hb'.trans (by
    have ht := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK' hg) hH
    linarith)

private theorem combine_moments {r C S M : ℝ} {H T U : ℝ≥0∞} {b bB : ℝ}
    (hr : 1 ≤ r) (hC : 0 < C) (hS : 0 ≤ S) (hM : 0 ≤ M)
    (hb : bB ≤ 2*b) (_hb₀ : 0 ≤ b)
    (hT : T ≤ ENNReal.ofReal (M*(1+Real.log r)) * H)
    (hU : ENNReal.ofReal b * U ≤ ENNReal.ofReal M * H)
    (hH : H ≤ ENNReal.ofReal (C*Real.exp (C*S)*r^(C*S))) :
    H + T + ENNReal.ofReal bB * U ≤
      ENNReal.ofReal ((1+C*S+(1+3*M)*(C*Real.exp (C*S))) *
        r^(1+C*S+(1+3*M)*(C*Real.exp (C*S)))) := by
  have hU' : ENNReal.ofReal bB * U ≤ ENNReal.ofReal (2*M) * H := calc
    _ ≤ ENNReal.ofReal (2*b) * U := mul_le_mul_left (ENNReal.ofReal_le_ofReal hb) _
    _ = ENNReal.ofReal 2 * (ENNReal.ofReal b * U) := by
      rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2), mul_assoc]
    _ ≤ _ := by rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2), mul_assoc]; gcongr
  have hlog := Real.log_le_sub_one_of_pos (show 0 < r by linarith)
  have hT' := hT.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (show 1+Real.log r ≤ r by linarith) hM)) H)
  have hcoef : 0 ≤ (1+3*M)*r := by positivity
  have hsum : H + ENNReal.ofReal (M*r)*H + ENNReal.ofReal (2*M)*H ≤
      ENNReal.ofReal ((1+3*M)*r)*H := by
    calc
      _ = (1 + ENNReal.ofReal (M*r) + ENNReal.ofReal (2*M))*H := by
        rw [add_mul, add_mul, one_mul]
      _ ≤ _ := by
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity : 0 ≤ M*r),
          ← ENNReal.ofReal_add (by positivity : 0 ≤ 1+M*r) (by positivity : 0 ≤ 2*M)]
        apply mul_le_mul_left
        apply ENNReal.ofReal_le_ofReal
        nlinarith [mul_nonneg hM (show 0 ≤ r-1 by linarith)]
  have h := (add_le_add (add_le_add le_rfl hT') hU').trans
    (hsum.trans (mul_le_mul_right hH _))
  rw [← ENNReal.ofReal_mul hcoef] at h
  refine h.trans (ENNReal.ofReal_le_ofReal ?_)
  have hpow : 1+C*S ≤ 1+C*S+(1+3*M)*(C*Real.exp (C*S)) := by
    linarith [show 0 ≤ (1+3*M)*(C*Real.exp (C*S)) by positivity]
  calc
    _ = ((1+3*M)*(C*Real.exp (C*S))) * r^(1+C*S) := by
      rw [Real.rpow_add (by linarith : 0 < r), Real.rpow_one]
      ring
    _ ≤ _ := mul_le_mul (by linarith [show 0 ≤ C*S by positivity])
      (Real.rpow_le_rpow_of_exponent_le hr hpow) (by positivity) (by positivity)

/-- The statement's bound, given the second comparison and free row estimates on
the admitted prefix. -/
theorem bound_at {bB : ℕ → ℝ} {S : ℝ}
    (H : GrowthInputs R X k A Cfree bB p rate B M S)
    (hp : 2 ≤ p) (hB : 1 ≤ B) (hM : 1 ≤ M) (hS : 0 ≤ S)
    {κ : ℕ → Lattice → ℝ} {Ag : ℕ → ℝ} {F : FormClass}
    (hg : ∀ j, (R.grid j).IsRegular Ag) (hκ : ∀ j, IsForm F (κ j))
    (hfree : IsFreeTower R.grid κ Cfree) (hX : X.IsCompatible R.grid k.val)
    [IsProbabilityMeasure (R.law X J)] {start : Set (X.Grp k)} (hA : PinStart X k start A) :
    PinGrowthAt R X bB k A p (finalConstant B M S) := by
  let μ := R.law X J
  let f := fields R X k A
  let H₀ := peak (R := R) (X := X) (k := k) (A := A) (p := p)
  let D₀ := gradient (R := R) (X := X) (k := k) (A := A) (p := p)
  let w := fun j => spinNoise (R.strength j)^2
  let K₁ := B*M+1+2*B*M
  let K₂ := 2*B*M*(2*(B+K₁)+2*B*M)+B*M^2+1+B
  let K := iterationConstant B M
  have hBn : 0 ≤ B := by linarith
  have hMn : 0 ≤ M := by linarith
  have hK₁ : 0 ≤ K₁ := by dsimp [K₁]; positivity
  have hK₂ : 1 ≤ K₂ := by
    dsimp [K₂]
    linarith [show 0 ≤ 2*B*M*(2*(B+K₁)+2*B*M)+B*M^2+B by positivity]
  have hKe : K = 1+2*K₁+B+B*K₂ := rfl
  have hK : 1 ≤ K := by rw [hKe]; linarith [mul_nonneg hBn (show 0 ≤ K₂ by linarith)]
  have htop : pinSup μ p (f k) ≤ 1 := by
    apply Finset.sup_le
    intro x _
    have hq := eLpNorm_le_of_ae_bound (p := ENNReal.ofReal p)
      (H.history.rotMem k le_rfl x).aestronglyMeasurable
      (C := 1) (Filter.Eventually.of_forall fun q => by
        dsimp [f, fields]; rw [PinRun.atLevel_top]; exact (hA.2.2.1 q x).1)
    simpa using hq
  have hDtop : D₀ k ≤ 2 := by
    have hh := (error_gradient (μ := μ) (p := p) (X.per k).step (f k)
      (by linarith : 1 ≤ p)).trans (mul_le_mul_right htop 2)
    norm_num at hh
    have ht := ENNReal.toReal_mono (by simp : (2 : ℝ≥0∞) ≠ ⊤) hh
    simpa [D₀, gradient] using ht
  have hstep (j : ℕ) (hj : j < k.val) :
      D₀ j ≤ D₀ (j+1)/2 + K*Real.sqrt (w j)*H₀ (j+1) := by
    have h := gradient_step H.history hp ⟨j, by omega⟩ hj hB hM (H.gradRows j hj)
    simpa only [w, Real.sqrt_sq (show 0 ≤ spinNoise (R.strength j) by
      unfold spinNoise; positivity), K, D₀, H₀] using h
  have hRec (i : ℕ) (hi : i ≤ k.val) : (pinSup μ p (f i)).toReal^2 ≤
      K+K*∑ j ∈ Finset.Ico i k.val, (D₀ (j+1)^2+w j*H₀ (j+1)^2) := by
    have ht := square_telescope f k.val hp hg hκ hfree hX H.history.rotMem htop
      B K₂ hB hK₂ H.rows w D₀ H₀ (fun j _ => sq_nonneg _)
      (fun j hj => (history_square H.history hp hB hM ⟨j, by omega⟩ hj).2) i hi
    have hsum : 0 ≤ ∑ j ∈ Finset.Ico i k.val, (D₀ (j+1)^2+w j*H₀ (j+1)^2) := by
      apply Finset.sum_nonneg
      intro j _
      dsimp [w]
      positivity
    have hb : B*K₂ ≤ K := by rw [hKe]; linarith
    have hb' : B ≤ K := by
      rw [hKe]; linarith [mul_nonneg hBn (show 0 ≤ K₂ by linarith)]
    exact ht.trans (add_le_add hb' (mul_le_mul_of_nonneg_right hb hsum))
  intro i hi
  let C := 10*K+4*K^3
  have hC : 0 < C := by dsimp [C]; positivity
  have hpeak := peak_growth f k.val D₀ w K S hK hS H.history.rotMem
    (fun j _ => ENNReal.toReal_nonneg) hDtop (fun j _ => sq_nonneg _) hstep hRec
    i.val hi.le (bB i / bB k) (H.ratio i hi.le) (H.budget i hi.le)
  have hmono : fieldPeak (μ := μ) (p := p) f k (i.val+1) ≤
      fieldPeak (μ := μ) (p := p) f k i := by
    unfold fieldPeak
    exact max_le_max le_rfl (Finset.sup_mono (Finset.Ico_subset_Ico_left
      (show i.val ≤ i.val+1 by omega)) |>.trans le_rfl)
  have ⟨hU, hT⟩ := H.mixed i hi
  have hT' := hT.trans (mul_le_mul_right hmono _)
  have hU' := hU.trans (mul_le_mul_right hmono _)
  have h := combine_moments (H.ratio i hi.le) hC hS hMn (H.bRatio i hi)
    (by linarith [(H.history.strength i hi).2]) hT' hU' hpeak
  exact (add_le_add (add_le_add (field_le_peak f k le_rfl hi.le) le_rfl) le_rfl).trans h

end SigmaModel.PinGrowthProof
