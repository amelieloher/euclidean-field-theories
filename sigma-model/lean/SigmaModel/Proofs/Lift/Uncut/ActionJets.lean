module

public import SigmaModel.Proofs.Lift.Uncut.BlockJets
public import SigmaModel.Proofs.Lift.FlatScore.ChartData
public import SigmaModel.Proofs.Lift.UncutEquivariance.ActionTrace
public import SigmaModel.Proofs.Spin.Auxiliary.PotentialScales
public import SigmaModel.Proofs.Spin.Smoothing.MainJets
public import SigmaModel.Proofs.Drift.Schur.AliasGeometry

/-! The joint local action has an ambient extension with polynomially bounded jets,
L3888, L3900, L4005 and L4016 (LiftUncutSmooth). -/

public section

namespace SigmaModel.LiftUncutSmoothProof

open Bg LiftFlatScore LiftGrowth LocDerivative
open scoped RealInnerProductSpace

noncomputable section

variable {n L : ℕ} [NeZero L]

private theorem restrict_jet {E I V : Type} [Fintype I] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {r : ℕ} {p : E} {f : (I → V) → ℝ} (R : I → E →L[ℝ] V)
    (hR : ∀ i, ‖R i‖ ≤ 1) {B : ℝ}
    (hf : JetAt r f (fun i => R i p) B) :
    JetAt r (fun u => f (fun i => R i u)) p B := by
  let M := ContinuousLinearMap.pi R
  have hM : ‖M‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u =>
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i =>
      ((R i).le_opNorm u).trans (by
        simpa using mul_le_mul_of_nonneg_right (hR i) (norm_nonneg u))
  have h := JetAt.affine M 0 (x := p)
    (by simpa [M] using hf : JetAt r f (0 + M p) B)
  simpa [M, max_eq_left hM] using h

private def patchMap (D : LiftStepData n L) (x : Fine D)
    (p : (Fine D → Amb n) × (Coarse D → Amb n)) :
    spinActionPatch (1 + Real.log D.strength) 0 → Amb n :=
  fun i => p.1 ((liftAux L D.strength).per 0 |>.proj
    (((liftAux L D.strength).per 0).lift x + i.val))

private def blockMap (D : LiftStepData n L) (Y : Coarse D)
    (p : (Fine D → Amb n) × (Coarse D → Amb n)) : D.grid.block ⊕ Unit → Amb n :=
  Sum.elim (fun k => p.1 ((liftAux L D.strength).per 0 |>.siteOf D.grid
    ((liftAux L D.strength).per 1) Y k)) (fun _ => p.2 Y)

/-- The ambient action uses radial normalization in the smooth remainder and
the observation logarithm, retaining the exact spin trace. -/
def jointAction (D : LiftStepData n L)
    (p : (Fine D → Amb n) × (Coarse D → Amb n)) : ℝ :=
  let M := SpinSmoothing.ambientMainPatch (n := n) D.rules D.level
    (1 + Real.log D.strength) D.strength D.form
  (∑ x, (M (patchMap D x p) + D.remainder (Tools.normalizeSpinField (patchMap D x p)))) -
    ∑ Y, blockLog D.grid D.strength (Tools.normalizeSpinField (blockMap D Y p))

theorem jointAction_trace (D : LiftStepData n L) {A : ℕ → ℝ} {F : FormClass}
    (hn : 3 ≤ n) (hg : D.grid.IsRegular A) (hform : IsForm F D.form)
    (hs : 3 ≤ 1 + Real.log D.strength) (q : Config (Fine D) n)
    (V : Config (Coarse D) n) :
    jointAction D (ambientConfig q, ambientConfig V) =
      D.chart.action q + D.chart.cost q V := by
  classical
  let T := (liftAux L D.strength).per 0
  let U := (liftAux L D.strength).per 1
  have hpatch (x : Fine D) : patchMap D x (ambientConfig q, ambientConfig V) =
      ambientConfig (fun i => q (T.proj (T.lift x + i.val))) := rfl
  have hblock (Y : Coarse D) : blockMap D Y (ambientConfig q, ambientConfig V) =
      ambientConfig (Sum.elim (fun k : D.grid.block => q (T.siteOf D.grid U Y k))
        (fun _ : Unit => V Y)) := by
    funext i
    cases i <;> rfl
  have ha : (∑ x : Fine D, (SpinSmoothing.ambientMainPatch (n := n) D.rules D.level
      (1 + Real.log D.strength) D.strength D.form
        (ambientConfig (fun i => q (T.proj (T.lift x + i.val)))) +
      D.remainder (ambientConfig (fun i => q (T.proj (T.lift x + i.val)))))) =
      spinActionFold T D.localAction q := by
    unfold spinActionFold
    apply Finset.sum_congr rfl
    intro x _
    change _ + _ = spinActionMain D.rules D.level (1 + Real.log D.strength) D.strength D.form
      (T.lift x) (q ∘ T.proj) + _
    have he : SpinSmoothing.ambientMainPatch (n := n) D.rules D.level
        (1 + Real.log D.strength) D.strength D.form
        (ambientConfig (fun i => q (T.proj (T.lift x + i.val)))) =
        spinActionMain D.rules D.level (1 + Real.log D.strength) D.strength D.form
          (T.lift x) (q ∘ T.proj) :=
      LiftUncut.main_patch_at T D.rules D.level hs D.strength hform (T.lift x) q
    rw [he]
    rfl
  have hc (Y : Coarse D) : blockLog D.grid D.strength
      (ambientConfig (Sum.elim (fun k : D.grid.block => q (T.siteOf D.grid U Y k))
        (fun _ : Unit => V Y))) =
      Real.log (D.grid.blockKernel D.strength
        (fun k => (q (T.siteOf D.grid U Y k) : Amb n)) (V Y)) := by
    unfold blockLog
    apply congrArg Real.log
    apply blockKernel_congr
    intro k hk
    simp [hk, ambientConfig]
  unfold jointAction
  simp only [hpatch, hblock, Tools.normalizeSpinField_trace, ha, hc]
  change spinActionFold T D.localAction q - (∑ Y : Coarse D, _) =
    spinActionFold T D.localAction q - Real.log ((liftAux L D.strength).locTransition
      (fun _ => D.grid) (fun _ => D.strength) 0 q V)
  unfold TorusChain.locTransition
  rw [Real.log_prod (fun Y _ => (blockKernel_pos (by omega : 0 < n) hg _ _ _).ne')]

private theorem remainder_jet {n r L : ℕ} [NeZero L] (D : LiftStepData n L)
    {Cjet : ℕ → ℝ} {d : ℕ → ℕ}
    (_hR : ContDiff ℝ (⊤ : ENat) D.remainder)
    (hwords : ∀ q w, LocWord.IsUnit w →
      |rotWord w D.remainder (ambientConfig q)| ≤ Cjet w.length * D.strength ^ d w.length)
    (hb : 1 ≤ D.strength) (hs : 1 ≤ Real.log D.strength)
    (A : ℝ) (hA : 1 ≤ A)
    (hnorm : ∀ q B, 0 ≤ B →
      (∀ w, LocWord.IsUnit w → w.length ≤ r →
        ‖rotWord w D.remainder (ambientConfig q)‖ ≤ B) →
      JetAt r (D.remainder ∘ Tools.normalizeSpinField) (ambientConfig q)
        (B * (A * (1 + (Fintype.card (spinActionPatch (1 + Real.log D.strength) 0) :
          ℝ))) ^ r)) :
    ∀ q, JetAt r (D.remainder ∘ Tools.normalizeSpinField) (ambientConfig q)
      ((1 + ∑ j ∈ Finset.range (r+1), |Cjet j|) * (A * (1 + 25 * 2^12)) ^ r *
        D.strength ^ ((∑ j ∈ Finset.range (r+1), d j) + 12*r)) := by
  classical
  let K := 1 + ∑ j ∈ Finset.range (r+1), |Cjet j|
  let E := ∑ j ∈ Finset.range (r+1), d j
  have hK : 0 < K := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  intro q
  have hh := hnorm q (K * D.strength ^ E) (by positivity) (fun w hw hl => by
    rw [Real.norm_eq_abs]
    refine (hwords q w hw).trans ?_
    have hm : w.length ∈ Finset.range (r+1) := Finset.mem_range.mpr (by omega)
    have he : d w.length ≤ E := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hm
    have hc : Cjet w.length ≤ K := (le_abs_self _).trans
      ((Finset.single_le_sum (f := fun j => |Cjet j|) (fun _ _ => abs_nonneg _) hm).trans
        (le_add_of_nonneg_left zero_le_one))
    exact mul_le_mul hc (pow_le_pow_right₀ hb he) (by positivity) hK.le)
  have hσ : 1 ≤ 1 + Real.log D.strength := by linarith
  have hσb : 1 + Real.log D.strength ≤ 2 * D.strength := by
    linarith [Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hb)]
  have hcard : 1 + (Fintype.card (spinActionPatch (1 + Real.log D.strength) 0) : ℝ) ≤
      (1 + 25 * 2^12) * D.strength ^ 12 := by
    have h := (SpinAuxPotential.patch_card_bound hσ).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hσb 12) (by norm_num))
    rw [mul_pow, ← mul_assoc] at h
    rw [add_mul, one_mul]
    linarith [one_le_pow₀ hb (n := 12)]
  refine hh.mono ?_
  calc
    _ ≤ (K * D.strength ^ E) * (A * ((1 + 25*2^12) * D.strength ^ 12)) ^ r := by gcongr
    _ = _ := by
      simp only [pow_add, mul_pow, pow_mul]
      ring

private theorem pair_read_jet {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]
    {n r : ℕ} (ix : I → X ⊕ Y) (q : Config X n) (V : Config Y n)
    (f : (I → Amb n) → ℝ) {B : ℝ}
    (hf : ∀ v : Config I n, JetAt r f (ambientConfig v) B) :
    JetAt r (fun p : (X → Amb n) × (Y → Amb n) =>
      f (fun i => Sum.elim p.1 p.2 (ix i))) (ambientConfig q, ambientConfig V) B := by
  let Lx (x : X) := (ContinuousLinearMap.proj x : (X → Amb n) →L[ℝ] Amb n).comp
    (ContinuousLinearMap.fst ℝ (X → Amb n) (Y → Amb n))
  let Ly (y : Y) := (ContinuousLinearMap.proj y : (Y → Amb n) →L[ℝ] Amb n).comp
    (ContinuousLinearMap.snd ℝ (X → Amb n) (Y → Amb n))
  let R := fun i => Sum.elim Lx Ly (ix i)
  have hR i : ‖R i‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro p
    rcases h : ix i with x | y
    · change ‖(Sum.elim Lx Ly (ix i)) p‖ ≤ _
      rw [h]
      change ‖p.1 x‖ ≤ 1 * max ‖p.1‖ ‖p.2‖
      rw [one_mul]
      exact (norm_le_pi_norm p.1 _).trans (le_max_left _ _)
    · change ‖(Sum.elim Lx Ly (ix i)) p‖ ≤ _
      rw [h]
      change ‖p.2 y‖ ≤ 1 * max ‖p.1‖ ‖p.2‖
      rw [one_mul]
      exact (norm_le_pi_norm p.2 _).trans (le_max_right _ _)
  have he (p : (X → Amb n) × (Y → Amb n)) (i : I) :
      R i p = Sum.elim p.1 p.2 (ix i) := by
    dsimp [R]
    cases ix i <;> rfl
  have hp : (fun i => R i (ambientConfig q, ambientConfig V)) =
      ambientConfig (fun i => Sum.elim q V (ix i)) := by
    funext i
    rw [he]
    change Sum.elim (ambientConfig q) (ambientConfig V) (ix i) =
      ((Sum.elim q V (ix i) : Sph n) : Amb n)
    cases ix i <;> rfl
  have hh := restrict_jet R hR (f := f) (p := (ambientConfig q, ambientConfig V))
    (hp.symm ▸ hf (fun i => Sum.elim q V (ix i)))
  simpa only [he] using hh

private theorem patchMap_jet (D : LiftStepData n L) (x : Fine D) {r : ℕ}
    (q : Config (Fine D) n) (V : Config (Coarse D) n)
    (f : (spinActionPatch (1 + Real.log D.strength) 0 → Amb n) → ℝ) {B : ℝ}
    (hf : ∀ v : Config (spinActionPatch (1 + Real.log D.strength) 0) n,
      JetAt r f (ambientConfig v) B) :
    JetAt r (fun p => f (patchMap D x p)) (ambientConfig q, ambientConfig V) B :=
  pair_read_jet (fun i : spinActionPatch (1 + Real.log D.strength) 0 =>
    Sum.inl ((liftAux L D.strength).per 0 |>.proj
    (((liftAux L D.strength).per 0).lift x + i.val))) q V f hf

private theorem blockMap_jet (D : LiftStepData n L) (Y : Coarse D) {r : ℕ}
    (q : Config (Fine D) n) (V : Config (Coarse D) n)
    (f : (D.grid.block ⊕ Unit → Amb n) → ℝ) {B : ℝ}
    (hf : ∀ v : Config (D.grid.block ⊕ Unit) n, JetAt r f (ambientConfig v) B) :
    JetAt r (fun p => f (blockMap D Y p)) (ambientConfig q, ambientConfig V) B := by
  have h := pair_read_jet (Sum.elim (fun k : D.grid.block => Sum.inl
    ((liftAux L D.strength).per 0 |>.siteOf D.grid ((liftAux L D.strength).per 1) Y k))
    (fun _ : Unit => Sum.inr Y)) q V f hf
  refine h.congr (Filter.Eventually.of_forall fun p => ?_)
  apply congrArg f
  funext i
  cases i <;> rfl

/-- Uniform ambient jets of the joint local action on all spin configurations. -/
theorem jointAction_jets (n L r : ℕ) [NeZero L] (hn : 3 ≤ n)
    (φ : ℝ → ℝ) (A : ℕ → ℝ) (F : FormClass) (σpoly : ℕ → ℕ → ℝ)
    (Bpoly : ℝ) (d : ℕ → ℕ) :
    ∃ E : ℕ, ∀ Cjet : ℕ → ℝ, ∃ K : ℝ, 0 < K ∧
      ∀ (D : LiftStepData n L), 1 ≤ D.strength → 1 ≤ Real.log D.strength →
        D.IsLocal φ A F σpoly Bpoly d Cjet →
        ∀ (q : Config (Fine D) n) (V : Config (Coarse D) n),
          JetAt r (jointAction D) (ambientConfig q, ambientConfig V) (K * D.strength ^ E) := by
  classical
  obtain ⟨C, hC, hM⟩ := SpinSmoothing.ambientMainPatch_jets n r
  obtain ⟨R, hR, hnorm⟩ := Tools.normalized_trace_jet n r
  obtain ⟨eB, B, hB, hbjet⟩ := blockLog_jets n r hn A
  let eR := (∑ j ∈ Finset.range (r+1), d j) + 12*r
  let E := 80 + max 1 (max eR eB)
  refine ⟨E, fun Cjet => ?_⟩
  let Kmain := max 1 (2 * F.upper + C * max 1 Bpoly) * 18 ^ r
  let Krem := (1 + ∑ j ∈ Finset.range (r+1), |Cjet j|) * (R * (1 + 25*2^12)) ^ r
  let Kblock := B * (2 + (L : ℝ)^2) ^ r
  let K := 1 + 4 * (L : ℝ)^2 * (Kmain + Krem + Kblock)
  have hKmain : 0 ≤ Kmain := by dsimp [Kmain]; positivity
  have hKrem : 0 ≤ Krem := by dsimp [Krem]; positivity
  have hKblock : 0 ≤ Kblock := by dsimp [Kblock]; positivity
  refine ⟨K, by dsimp [K]; positivity, ?_⟩
  intro D hb hs hlocal q V
  obtain ⟨hgrid, hreg, hform, -, hcoef, -, hrem, -, hwords⟩ := hlocal
  let σ := 1 + Real.log D.strength
  let M := SpinSmoothing.ambientMainPatch (n := n) D.rules D.level σ D.strength D.form
  let p := (ambientConfig q, ambientConfig V)
  have hσ : 1 ≤ σ := by dsimp [σ]; linarith
  have hcoef' : CoefBound (D.rules.poly D.level) σpoly (max 1 Bpoly) :=
    fun o ho => ⟨(hcoef o ho).1, fun S =>
      ((hcoef o ho).2 S).trans (le_max_right _ _)⟩
  obtain ⟨hMs, hMj⟩ := hM D.rules D.level σ D.strength D.form F σpoly (max 1 Bpoly)
    hσ hb (by positivity) hcoef' hform
  have hmain (v : Config (spinActionPatch σ 0) n) :
      JetAt r M (ambientConfig v) (Kmain * D.strength) := by
    refine ⟨hMs.contDiffAt.of_le (by simp), fun j hj => (hMj v j hj).trans ?_⟩
    dsimp [Kmain]
    calc
      _ ≤ (max 1 (2 * F.upper + C * max 1 Bpoly) * D.strength) * 18 ^ r := by
        gcongr <;> first | exact le_max_right _ _ | norm_num
      _ = _ := by ring
  have hRj := remainder_jet D hrem (fun v w hw => (hwords v w hw).1) hb hs
    R hR (hnorm D.remainder hrem)
  have hpatch (x : Fine D) :
      JetAt r (fun v => M (patchMap D x v) +
        D.remainder (Tools.normalizeSpinField (patchMap D x v))) p
        (Kmain * D.strength + Krem * D.strength ^ eR) :=
    patchMap_jet D x q V (fun y => M y + D.remainder (Tools.normalizeSpinField y))
      (fun v => (hmain v).add (hRj v))
  have hcB : (Fintype.card (D.grid.block ⊕ Unit) : ℝ) = (L : ℝ)^2 + 1 := by
    rw [Fintype.card_sum, Fintype.card_unit, Fintype.card_coe, Nat.cast_add, Nat.cast_one,
      hgrid, DriftSchur.ordinaryBlock_card (hgrid ▸ hreg.lawful), Nat.cast_pow]
  have hblock (Y : Coarse D) :
      JetAt r (fun v => blockLog D.grid D.strength (Tools.normalizeSpinField (blockMap D Y v)))
        p (Kblock * D.strength ^ eB) := by
    refine blockMap_jet D Y q V (blockLog D.grid D.strength ∘ Tools.normalizeSpinField) ?_
    intro v
    refine (hbjet D.grid D.strength hreg hb v).mono ?_
    rw [hcB]
    dsimp [Kblock]
    ring_nf
    exact le_rfl
  have hsum := (JetAt.sum Finset.univ fun x _ => hpatch x).sub
    (JetAt.sum Finset.univ fun Y _ => hblock Y)
  refine hsum.mono ?_
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hlog : Real.log D.strength ≤ D.strength := by
    linarith [Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hb)]
  have hcard := sites_card_bound L hs
  have hcard' := blocks_card_bound L hs
  let V₀ := max 1 (max eR eB)
  have he₁ : 1 ≤ V₀ := le_max_left _ _
  have he₂ : eR ≤ V₀ := (le_max_left _ _).trans (le_max_right _ _)
  have he₃ : eB ≤ V₀ := (le_max_right _ _).trans (le_max_right _ _)
  have hscale := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (zero_le_one.trans hs) hlog 80) (by positivity : 0 ≤ 4 * (L : ℝ)^2)
  have hMain : Kmain * D.strength ≤ Kmain * D.strength ^ V₀ :=
    mul_le_mul_of_nonneg_left ((pow_one D.strength).symm.le.trans
      (pow_le_pow_right₀ hb he₁)) hKmain
  have hRem : Krem * D.strength ^ eR ≤ Krem * D.strength ^ V₀ :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb he₂) hKrem
  have hBlock : Kblock * D.strength ^ eB ≤ Kblock * D.strength ^ V₀ :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb he₃) hKblock
  have hN : 0 ≤ 4 * (L : ℝ)^2 * D.strength^80 :=
    mul_nonneg (by positivity) (pow_nonneg (zero_le_one.trans hb) _)
  calc
    _ ≤ (4 * (L : ℝ)^2 * D.strength^80) *
        (Kmain * D.strength ^ V₀ + Krem * D.strength ^ V₀) +
        (4 * (L : ℝ)^2 * D.strength^80) * (Kblock * D.strength ^ V₀) :=
      add_le_add (mul_le_mul (hcard.trans hscale) (add_le_add hMain hRem)
        (add_nonneg (mul_nonneg hKmain (zero_le_one.trans hb))
          (mul_nonneg hKrem (pow_nonneg (zero_le_one.trans hb) _))) hN)
        (mul_le_mul (hcard'.trans hscale) hBlock
          (mul_nonneg hKblock (pow_nonneg (zero_le_one.trans hb) _)) hN)
    _ = (4 * (L : ℝ)^2 * (Kmain + Krem + Kblock)) * D.strength ^ E := by
      dsimp [E, V₀]
      rw [pow_add]
      ring
    _ ≤ _ := by gcongr; exact le_add_of_nonneg_left zero_le_one

end

end SigmaModel.LiftUncutSmoothProof
