module

public import SigmaModel.Proofs.Lift.FlatCost.SliceReadout
public import SigmaModel.Proofs.Lift.FlatCost.CostKernel
public import SigmaModel.Proofs.Lift.FlatCost.CostPolynomial
import SigmaModel.Proofs.Obs.Energy.BlockSites
import SigmaModel.Proofs.Obs.TorusStep.Distance

/-! The LiftFlatCost one-block expansion in the fixed common coordinates (L3892–L3896). -/

@[expose] public section

open scoped Matrix RealInnerProductSpace
open MvPolynomial
namespace SigmaModel.LiftFlat

open Bg (spinProj)

noncomputable section

variable {n L : ℕ} [NeZero L] (D : LiftStepData n L)

def costSite (g : StepGrid) (Y : Coarse D) (k : Lattice) : Fine D :=
  ((liftAux L D.strength).per 0).siteOf g ((liftAux L D.strength).per 1) Y k

def costSlice (g : StepGrid) (R : ℝ) (e : Sph n) (Y : Coarse D) (p : D.CommonCoords) :
    Slice (Option g.block) n :=
  sliceAt D R e (fun k => costSite D g Y (k.elim 0 Subtype.val)) (fun _ => Y) p

def costVariables (g : StepGrid) (Y : Coarse D) :
    Option g.block × Fin n → D.InputCoord ⊕ D.OutputCoord
  | (none, i) => Sum.inr (Y, i)
  | (some k, i) => Sum.inl (costSite D g Y k, i)

def costQuartic (g : StepGrid) (e : Sph n) (Y : Coarse D) :
    MvPolynomial (D.InputCoord ⊕ D.OutputCoord) ℝ :=
  rename (costVariables D g Y) (costQuarticPoly (fun k : g.block => g.weight k) e)

theorem costQuartic_degree (g : StepGrid) (e : Sph n) (Y : Coarse D) :
    (costQuartic D g e Y).totalDegree ≤ 4 :=
  (totalDegree_rename_le _ _).trans (costQuarticPoly_degree _ _)

def costRadius (g : StepGrid) : ℝ := ∑ k : g.block, g.centreDist k 0

theorem costRadius_nonneg (g : StepGrid) : 0 ≤ costRadius g :=
  Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _

theorem costQuartic_bound {g : StepGrid} {A : ℕ → ℝ} (hg : g.IsRegular A)
    (hgrid : D.grid = g)
    (hT : ((liftAux L D.strength).per 0).IsCoarse g ((liftAux L D.strength).per 1))
    (e : Sph n) (Y : Coarse D) :
    liftPolyNorm (D.polyWeight 1 Y) (costQuartic D g e Y) ≤
      ((n : ℝ) * ((n : ℝ) * ((n : ℝ) + 2)) +
        (n + (n : ℝ) * (1 + n) ^ 2) ^ 2 / 8) * (Real.exp (costRadius g)) ^ 4 := by
  let W := Real.exp (costRadius g)
  let w := D.polyWeight 1 Y
  let f := costVariables D g Y
  let P := costQuarticPoly (fun k : g.block => g.weight k) e
  have hw (i : D.InputCoord ⊕ D.OutputCoord) : 0 ≤ w i := by
    cases i <;> exact (Real.exp_pos _).le
  have hw' (i : Option g.block × Fin n) : w (f i) ≤ W := by
    obtain ⟨i, j⟩ := i
    cases i with
    | none =>
      apply Real.exp_le_exp.mpr
      have hd : ((liftAux L D.strength).per 1).dist Y Y ≤ 0 := by
        simpa [euclNorm] using ObsTorus.dist_le ((liftAux L D.strength).per 1)
          (x := Y) (y := Y) (z := 0) (by simp)
      change 1 * (L : ℝ) * _ ≤ _
      exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hd).trans (costRadius_nonneg g)
    | some k =>
      apply Real.exp_le_exp.mpr
      change 1 * (liftAux L D.strength).liftParentDist D.grid 0 (costSite D g Y k) Y ≤ _
      rw [one_mul, hgrid]
      refine (siteOf_parentDist (liftAux L D.strength) 0 hT Y k).trans ?_
      exact Finset.single_le_sum (f := fun j : g.block => g.centreDist j 0)
        (fun _ _ => Real.sqrt_nonneg _)
        (Finset.mem_univ k)
  have hW : 1 ≤ W := Real.one_le_exp (costRadius_nonneg g)
  exact (polyNorm_rename w hw f P).trans
    ((polyNorm_mono (fun i => hw (f i)) hw' P).trans
      ((polyNorm_constWeight W hW P 4 (costQuarticPoly_degree _ _)).trans
        (mul_le_mul_of_nonneg_right
          (costQuarticPoly_norm (fun k : g.block => g.weight k)
            (fun k => LocDerivative.weight_nonneg hg k)
            (ObsEnergy.grid_weight_sum hg) e) (by positivity))))

private theorem cost_eval_formula (g : StepGrid) (e : Sph n) (Y : Coarse D)
    (w : D.OutputCoord → ℝ) (ξ : D.InputCoord → ℝ) :
    let q : Option g.block → Amb n :=
      fun k => k.elim (coordinatesAt w Y) (fun k => coordinatesAt ξ (costSite D g Y k))
    let u := spinProj e (q none)
    let m := ∑ k : g.block, g.weight k • q (some k)
    let a := ∑ k : g.block, g.weight k * ‖q (some k)‖ ^ 2
    D.evalCommon (costQuartic D g e Y) (w, ξ) =
      (-(a / 2 - ‖m‖ ^ 2 / 2)) * inner ℝ (u - m) m + ((‖m‖ ^ 2 - ‖u‖ ^ 2) / 2) ^ 2 / 2 := by
  intro q u m a
  let P := costQuarticPoly (fun k : g.block => g.weight k) e
  let f := costVariables D g Y
  have he : (Sum.elim ξ w) ∘ f = fun i => q i.1 i.2 := by
    funext i
    obtain ⟨i, j⟩ := i
    cases i <;> rfl
  change eval (Sum.elim ξ w) (rename f P) = _
  rw [eval_rename, he]
  exact eval_costQuarticPoly _ _ _

theorem cost_eval {g : StepGrid} {A : ℕ → ℝ} (hg : g.IsRegular A)
    (hgrid : D.grid = g)
    (hT : ((liftAux L D.strength).per 0).IsCoarse g ((liftAux L D.strength).per 1))
    (e : Sph n) (Y : Coarse D) (p : D.CommonCoords)
    {R : ℝ} (hR : 0 < R) (hR' : R ≤ Real.log D.strength ^ 60) (hs : 0 < Real.log D.strength)
    (hb : 0 < D.strength) (hgR : |spinNoise D.strength| * R ≤ 1 / 64)
    (hw : (n + 1 : ℝ) * ‖p.1‖ ≤ R) (hz : (n + 1 : ℝ) * ‖p.2‖ ≤ R) :
    let P := blockData g (costSlice D g R e Y p)
    let ξ := D.chart.flatCoords e p.1 p.2
    let μ : Amb n := WithLp.toLp 2 (fun i => ∑ x, D.chart.avg Y x * ξ (x, i))
    μ = R • P.m ∧ spinProj e (coordinatesAt p.1 Y) = R • P.u ∧
      D.evalCommon (costQuartic D g e Y) (p.1, ξ) = R ^ 4 * P.quartic := by
  intro P ξ μ
  let X := fun k : Option g.block => costSite D g Y (k.elim 0 Subtype.val)
  let A₀ := costSlice D g R e Y p
  have hparent : D.chart.parent ∘ X = fun _ => Y := by
    funext k
    have h0 : 0 ∈ g.block := by
      simpa [hg.lawful.origin] using ObsEnergy.offset_mem hg.lawful (0 : Lattice)
    have hx : k.elim (0 : Lattice) Subtype.val ∈ g.block := by
      cases k with
      | none => exact h0
      | some k => exact k.property
    change ((liftAux L D.strength).per 0).blockOf D.grid _ (X k) = Y
    rw [hgrid]
    exact siteOf_parent hg.lawful hT Y ⟨_, hx⟩
  have hr k := slice_input_read D R e X p k hR hR' hs hb hgR hw hz
  simp only [hparent] at hr
  have hξ (k : g.block) : coordinatesAt ξ (costSite D g Y k) = R • sliceInput A₀ (some k) :=
    (hr (some k)).2
  have hout := (slice_output_read D R e X (fun _ => Y) p none hR hgR hw).2
  refine ⟨?_, hout, ?_⟩
  · ext j
    change (∑ x, foldKernel ((liftAux L D.strength).per 1).lift
      ((liftAux L D.strength).per 0).proj D.grid.avg Y x * ξ (x, j)) =
        (R • P.m : Amb n) j
    rw [hgrid, fold_avg_eq hg.lawful hT]
    change (∑ k ∈ g.block, g.weight k * ξ (costSite D g Y k, j)) = _
    rw [Finset.sum_subtype g.block (fun _ => Iff.rfl)
      (fun k => g.weight k * ξ (costSite D g Y k, j))]
    have hcoord (k : g.block) := congrArg (fun v : Amb n => v j) (hξ k)
    change ∑ k : g.block, g.weight k * (coordinatesAt ξ (costSite D g Y k)) j = _
    simp only [hcoord, P, blockData, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum,
      Finset.sum_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  · let q : Option g.block → Amb n :=
      fun k => k.elim (coordinatesAt p.1 Y) (fun k => coordinatesAt ξ (costSite D g Y k))
    rw [cost_eval_formula D g e Y p.1 ξ]
    have hmean : (∑ k : g.block, g.weight k • q (some k)) = R • P.m := by
      simp only [q, Option.elim_some, hξ, P, blockData, Finset.smul_sum]
      exact Finset.sum_congr rfl fun k _ => smul_comm (g.weight k) R _
    have hsq : (∑ k : g.block, g.weight k * ‖q (some k)‖ ^ 2) = R ^ 2 * P.A₂ := by
      simp only [q, Option.elim_some, hξ, P, blockData, norm_smul, Real.norm_of_nonneg hR.le,
        mul_pow, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    dsimp only
    rw [hmean, hsq, show spinProj e (q none) = R • P.u from hout]
    rw [CostGraphData.quartic, CostGraphData.invCorrection₀,
      CostGraphData.normal₀, CostGraphData.delta₀]
    simp only [← smul_sub, real_inner_smul_left, real_inner_smul_right, norm_smul,
      Real.norm_of_nonneg hR.le, mul_pow]
    ring

end

end SigmaModel.LiftFlat
