module

public import SigmaModel.Proofs.Del.RefinementEstimates.Kernel
public import SigmaModel.Proofs.Del.RefinementEstimates.Residual
import SigmaModel.Proofs.Del.RefinementEstimates.LocalPrediction

/-!
# DelRefinementEstimates: local chord and residual bounds across one step
Local prediction and the normal equations yield P2:L4432–4439 for tracked samples.
-/

public section

namespace SigmaModel.DelRefinementEstimates

open Compact Del
open scoped Matrix

/-- The linear data and uniform estimates used to propagate bounds across a reverse step. -/
structure WindowStep (g : Grid) (n : ℕ) where
  φ : ℝ → ℝ
  K : Matrix g.X g.X ℝ
  J : Matrix g.Y g.Y ℝ
  S : Config g.Y n → Config g.X n
  τ : ℝ
  rate : ℝ
  row : ℝ
  predRate : ℝ
  predRow : ℝ
  contraction : ℝ
  weight : ℝ
  correction : ℝ
  defect : ℝ
  rate_pos : 0 < rate
  row_nonneg : 0 ≤ row
  predRate_pos : 0 < predRate
  predRow_nonneg : 0 ≤ predRow
  correction_nonneg : 0 ≤ correction
  fine_decay : ∀ x y, |K x y| ≤ row*Real.exp (-rate*siteDist x y)
  coarse_decay : ∀ x y, |J x y| ≤ row*Real.exp (-rate*siteDist x y)
  normal : g.A φ K * g.P φ K = (g.Q φ).transpose
  prediction : g.PredictionBound φ K predRate predRow
  prediction_mass : ∀ x, ∑ y, g.P φ K x y = 1
  weight_bound : ∀ x, |g.Q φ (g.index x) x| ≤ weight
  identity_error : ∀ y, ∑ z, |J y z - (if y = z then 1 else 0) +
    (g.Q φ*g.P φ K) y z| ≤ defect
  pred_chord : ∀ (V : Config g.Y n) d, 0 ≤ d → (∀ e : Bond g.coarse, chord V e ≤ d) →
    ∀ e : Bond g.fine, ‖g.predict φ K V e.1 - g.predict φ K V e.tip‖ ≤ contraction*d
  minimum_prediction : ∀ V ∈ chart τ, ∀ d, 0 ≤ d →
    (∀ e : Bond g.coarse, chord V e ≤ d) →
    ∀ x, ‖(S V x : Amb n)-g.predict φ K V x‖ ≤ correction/2*d^2
  minimum_locality : ∀ V ∈ chart τ, ∀ V' ∈ chart τ, ∀ A : Finset g.Y, A.Nonempty →
    (∀ y ∉ A, V y = V' y) → ∀ x, dist (S V x) (S V' x) ≤
      correction*Real.exp (-rate*Hist.setDistance {g.index x} A)

namespace WindowStep

variable {g : Grid} {n : ℕ} (P : WindowStep g n)

private theorem spin_coordinate_le (s : Sph n) (j : Fin n) : |(s : Amb n) j| ≤ 1 :=
  (PiLp.norm_apply_le (s : Amb n) j).trans_eq (by
    simpa only [dist_zero_right] using Metric.mem_sphere.mp s.property)

private theorem pred_abs_bound (V : Config g.Y n) (x : g.X) (j : Fin n) :
    |g.predict P.φ P.K V x j| ≤ P.predRow*CompactMargins.expMass P.predRate := by
  rw [predict_coord, Matrix.mulVec, dotProduct]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simp only [abs_mul]
  calc
    _ ≤ ∑ y : g.Y, |g.P P.φ P.K x y| :=
      Finset.sum_le_sum fun y _ =>
        mul_le_of_le_one_right (abs_nonneg _) (spin_coordinate_le (V y) j)
    _ ≤ ∑ y : g.Y, P.predRow*Real.exp (-P.predRate*siteDist (g.index x) y) := by
      refine Finset.sum_le_sum fun y _ =>
        (le_add_of_nonneg_right ?_).trans (P.prediction x y 0)
      positivity
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (CompactMargins.site_exp_sum P.predRate_pos _)
        P.predRow_nonneg

/-- The local residual after reflection: the two tails come respectively from replacing the
coarse field outside its square and discarding the prediction error outside the fine window. -/
theorem residual_after_extension (V W : Config g.Y n) (U : Config g.X n)
    (x : g.X) (j : Fin n) (m : ℕ) {d E : ℝ} (hE : 0 ≤ E)
    (hW : ∀ y, siteDist (g.index x) y ≤ m → W y = V y)
    (hJ : |(P.J *ᵥ fun y => (V y : Amb n) j) (g.index x)| ≤ d)
    (hU : ∀ y, siteDist x y ≤ m →
      ‖(U y : Amb n)-g.predict P.φ P.K W y‖ ≤ E) :
    |(P.K *ᵥ fun y => (U y : Amb n) j) x| ≤
      P.weight*(d+P.defect+2*P.row*CompactMargins.expMass (P.rate/2)*
        Real.exp (-(P.rate/2)*m)) +
      P.row*CompactMargins.expMass (P.rate/2)*
        (E+(1+P.predRow*CompactMargins.expMass P.predRate)*Real.exp (-(P.rate/2)*m)) := by
  let u := fun y => (U y : Amb n) j
  let v := fun y => (V y : Amb n) j
  let w := fun y => (W y : Amb n) j
  let T := P.row*CompactMargins.expMass (P.rate/2)
  have hcoarse : |(P.J *ᵥ (w-v)) (g.index x)| ≤ T*(0+2*Real.exp (-(P.rate/2)*m)) := by
    apply local_row_action P.J _ P.rate_pos P.row_nonneg (by norm_num) (by norm_num)
      _ m (P.coarse_decay _)
    · intro y
      exact (abs_sub _ _).trans (by
        linarith [spin_coordinate_le (W y) j, spin_coordinate_le (V y) j])
    · intro y hy
      simp [w, v, hW y hy]
  have hcoarse' : |(P.J *ᵥ w) (g.index x)| ≤ d+2*T*Real.exp (-(P.rate/2)*m) := by
    have h : P.J *ᵥ w = P.J *ᵥ v + P.J *ᵥ (w-v) := by rw [Matrix.mulVec_sub]; abel
    rw [h, Pi.add_apply]
    refine (abs_add_le _ _).trans ?_
    linarith
  have hfine : |(P.K *ᵥ (u-g.P P.φ P.K *ᵥ w)) x| ≤
      T*(E+(1+P.predRow*CompactMargins.expMass P.predRate)*Real.exp (-(P.rate/2)*m)) := by
    apply local_row_action P.K _ P.rate_pos P.row_nonneg hE
      (by have := (CompactMargins.expMass_pos P.predRate_pos).le
          positivity [P.predRow_nonneg]) x m (P.fine_decay x)
    · intro y
      simp only [Pi.sub_apply, u, w, ← predict_coord]
      exact (abs_sub _ _).trans (add_le_add (spin_coordinate_le (U y) j) (P.pred_abs_bound W y j))
    · intro y hy
      simp only [Pi.sub_apply, u, w, ← predict_coord, ← PiLp.sub_apply]
      exact (PiLp.norm_apply_le _ _).trans (hU y hy)
  have h := residual_step_local P.φ P.K P.J u w P.normal P.identity_error
    (fun y => spin_coordinate_le (W y) j) x hcoarse' hfine (P.weight_bound x)
  dsimp [T] at h
  exact h.trans_eq (by ring)

/-- Reflect the tracked parent field and estimate the error of predicting the fine field. -/
theorem predict_window {r : ℕ} (hR : 4*r+1 ≤ g.coarse) (o : g.Y)
    (V : Config g.Y n) (U : Config g.X n) (xSet : Set g.X)
    {d acc : ℝ} (hd : 0 ≤ d) (hdt : d < P.τ) (hV : V ∈ chart P.τ)
    (hchord : ∀ e : Bond g.coarse, e.1 ∈ ball o r → chord V e ≤ d)
    (m : ℕ) (htrack : ∀ x ∈ xSet, dist (U x) (P.S V x) ≤ acc)
    (hroom : ∀ x ∈ xSet, ∀ y, siteDist y (g.index x) ≤ m → y ∈ ball o r) :
    ∃ W : Config g.Y n,
      (∀ y ∈ ball o r, W y = V y) ∧ (∀ e : Bond g.coarse, chord W e ≤ d) ∧
      ∀ x ∈ xSet, ‖(U x : Amb n)-g.predict P.φ P.K W x‖ ≤
        acc+P.correction/2*d^2+P.correction*Real.exp (-P.rate*m) :=
  local_prediction hR o V U xSet P.correction_nonneg P.rate_pos.le hd hdt hV hchord
    P.φ P.K P.S (fun W hW h => P.minimum_prediction W hW d hd h)
    P.minimum_locality m htrack hroom

end WindowStep

open Stiff

/-- Read the predictor and the local minimum estimates at the actual step of a chain. -/
@[expose] noncomputable def chainWindowStep {L : ℕ} {r : Rules 3 L}
    {H β : ℝ} {R : ℕ} {hs : (r.schedule H β R).Valid} {rate row : ℝ}
    (hr : r.Valid) (D : Chain (r.schedule H β R) hs) (hD : r.ChainValid D)
    (ha : 0 < rate) (har : rate ≤ r.ac) (hrow₀ : 0 ≤ row)
    (hrow : ∀ i x y, |D.K false i x y| ≤ row*Real.exp (-rate*siteDist x y))
    (l : Fin (r.schedule H β R).J)
    (S : Config ((r.schedule H β R).grid hs false l).Y 3 →
      Config ((r.schedule H β R).grid hs false l).X 3)
    (hS : ((r.schedule H β R).grid hs false l).MinimumFamily
      r.φ (D.b l.val) r.t.τ (D.incoming false l) S) :
    WindowStep ((r.schedule H β R).grid hs false l) 3 := by
  have ho := hD.2.2.1 false l
  have hstep := (hD.2.2.2.2.2.2.1 l).2.2
  obtain ⟨hB, haP, hQ⟩ : 0 < r.B ∧ 0 < r.aPred ∧ 1 ≤ r.Cquad := by
    unfold Rules.Valid at hr
    tauto
  refine
    { φ := r.φ
      K := D.K false l.castSucc
      J := D.K false l.succ
      S := S
      τ := 4*r.t.τ
      rate := rate
      row := row
      predRate := r.aPred
      predRow := r.B
      contraction := r.Cpred/L
      weight := r.Cpred/(L : ℝ)^2
      correction := r.Cquad
      defect := r.Cquad/D.b l.val
      rate_pos := ha
      row_nonneg := hrow₀
      predRate_pos := haP
      predRow_nonneg := hB.le
      correction_nonneg := zero_le_one.trans hQ
      fine_decay := hrow l.castSucc
      coarse_decay := hrow l.succ
      normal := ho.2.2.2.2.1
      prediction := ho.2.2.2.2.2.1
      prediction_mass := ho.2.2.2.2.2.2.1
      weight_bound := fun x => hstep.1 _ x
      identity_error := hstep.2.1
      pred_chord := hstep.2.2.1
      minimum_prediction := fun V hV d hd hv => (hstep.2.2.2 S hS).2.1 V hV d hd hv
      minimum_locality := ?_ }
  intro V hV V' hV' A hA hA' x
  refine ((hstep.2.2.2 S hS).2.2 V hV V' hV' A hA hA' x).trans ?_
  gcongr

end SigmaModel.DelRefinementEstimates
