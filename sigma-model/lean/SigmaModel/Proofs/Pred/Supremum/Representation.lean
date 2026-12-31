module
public import SigmaModel.Proofs.Pred.Supremum.Action
public import SigmaModel.Proofs.Pred.Supremum.Difference
public import SigmaModel.Proofs.Pred.Supremum.Weighted

/-! Massive Green representation for bounded solutions, P2:L2419–2421. -/

public section
namespace SigmaModel.PredSup
noncomputable section
open SigmaModel.Pred SigmaModel.Compact

@[expose] def residual (L : ℕ) (Q : Lattice → Lattice → ℝ) (u f : Lattice → ℝ) (x : Lattice) :
    ℝ := f x + ((L : ℝ)^2)⁻¹ * u x - action Q u x

theorem representation {g : Grid} {φ : ℝ → ℝ} {κ G : Lattice → ℝ}
    {K : Lattice → Lattice → ℝ} {J : Edge → Edge → ℝ}
    {u f : Lattice → ℝ} {v : Edge → ℝ}
    (hD : DivergenceForm (K - convKer κ) J) (hS : Solves (g.liftA φ K) u f v)
    (hInv : IsPlaneInverse (convKer κ + (((g.L : ℝ)^2)⁻¹) • kerOne) (convKer G))
    {rκ rG rJ rQ U F V : ℝ} (hκ : RowMass (convKer κ) rκ) (hG : RowMass (convKer G) rG)
    (hJ : RowMass J rJ) (hQ : RowMass (blockKernel g φ) rQ)
    (hU : ∀ x, |u x| ≤ U) (hF : ∀ x, |f x| ≤ F) (hV : ∀ e, |v e| ≤ V) :
    let f₀ := residual g.L (blockKernel g φ) u f
    let w := action J (grad u)
    let right := kerMul (convKer G) (kerT difference)
    (∀ x, u x = action (convKer G) f₀ x + action right v x - action right w x) ∧
    ∀ e, grad u e = action (kerMul difference (convKer G)) f₀ e +
      action (kerMul difference right) v e - action (kerMul difference right) w e := by
  dsimp only
  let f₀ := residual g.L (blockKernel g φ) u f
  let w := action J (grad u)
  let right := kerMul (convKer G) (kerT difference)
  let W := convKer κ + (((g.L : ℝ)^2)⁻¹) • kerOne
  have hUn : 0 ≤ U := (abs_nonneg _).trans (hU 0)
  have hFn : 0 ≤ F := (abs_nonneg _).trans (hF 0)
  have hVn : 0 ≤ V := (abs_nonneg _).trans (hV (0,0))
  have hrJ := rowMass_bound_nonneg hJ
  have hrQ := rowMass_bound_nonneg hQ
  have hrG := rowMass_bound_nonneg hG
  have hgrad (e : Edge) : |grad u e| ≤ 2*U := by
    unfold grad
    have h := abs_sub_le (u (e.1+unitStep e.2)) 0 (u e.1)
    simp only [sub_zero, zero_sub, abs_neg] at h
    linarith [hU (e.1+unitStep e.2), hU e.1]
  have hw (e : Edge) : |w e| ≤ rJ*(2*U) := action_sup hJ (by positivity) hgrad e
  have hres (x : Lattice) : |f₀ x| ≤ F+|((g.L : ℝ)^2)⁻¹| *U+rQ*U := by
    unfold f₀ residual
    calc
      _ ≤ |f x + ((g.L : ℝ)^2)⁻¹*u x| + |action (blockKernel g φ) u x| := by
        simpa using abs_sub_le (f x + ((g.L : ℝ)^2)⁻¹*u x) 0
          (action (blockKernel g φ) u x)
      _ ≤ _ := by
        rw [show F+|((g.L : ℝ)^2)⁻¹| *U+rQ*U =
          (F+|((g.L : ℝ)^2)⁻¹| *U)+rQ*U by rfl]
        exact add_le_add ((abs_add_le _ _).trans
          (by rw [abs_mul]; exact add_le_add (hF x) (mul_le_mul_of_nonneg_left
            (hU x) (abs_nonneg _)))) (action_sup hQ hUn hU x)
  have hDmat : K = convKer κ + kerMul (kerT difference) (kerMul J difference) := by
    have h := divergence_kernel hD
    ext x y
    have he := congrFun (congrFun h x) y
    simp only [Pi.sub_apply, Pi.add_apply] at he ⊢
    linarith
  have hJD := rowMass_mul (by norm_num : (0:ℝ) ≤ 2) hJ rowMass_difference
  have hDTJD := rowMass_mul (by positivity : 0 ≤ rJ*2) rowMass_transpose_difference hJD
  have hW : RowMass W (rκ+|((g.L : ℝ)^2)⁻¹| *1) :=
    rowMass_add hκ (rowMass_smul _ rowMass_one)
  have hWact (x : Lattice) : action W u x =
      f₀ x + action (kerT difference) v x - action (kerT difference) w x := by
    have he := (hS.2 x).tsum_eq
    change action (g.liftA φ K) u x = f x+div v x at he
    have hAmat : g.liftA φ K = (convKer κ +
        kerMul (kerT difference) (kerMul J difference)) + blockKernel g φ := by
      funext x y
      simp only [Grid.liftA, blockKernel, Pi.add_apply, hDmat]
    rw [hAmat, action_add_kernel (rowMass_add hκ hDTJD) hQ hU,
      action_add_kernel hκ hDTJD hU,
      action_assoc rowMass_transpose_difference hJD hUn hU] at he
    have haux : action (kerMul J difference) u = w := by
      funext y
      rw [action_assoc hJ rowMass_difference hUn hU]
      congr 1
      funext e
      exact difference_action u e
    rw [haux, ← transpose_difference_action v] at he
    unfold W f₀ residual
    rw [action_add_kernel hκ (rowMass_smul _ rowMass_one) hU,
      action_smul_kernel, action_one]
    linarith
  have hGWinv : kerMul (convKer G) W = kerOne := by
    funext x y
    exact (hInv x y).2.tsum_eq
  have hright : RowMass right (rG*4) :=
    rowMass_mul (by norm_num : (0:ℝ) ≤ 4) hG rowMass_transpose_difference
  have hdivv (x : Lattice) : |action (kerT difference) v x| ≤ 4*V :=
    action_sup rowMass_transpose_difference hVn hV x
  have hdivw (x : Lattice) : |action (kerT difference) w x| ≤ 4*(rJ*(2*U)) :=
    action_sup rowMass_transpose_difference (by positivity) hw x
  have hsum (x : Lattice) : |f₀ x+action (kerT difference) v x| ≤
      F+|((g.L : ℝ)^2)⁻¹| *U+rQ*U+4*V :=
    (abs_add_le _ _).trans (add_le_add (hres x) (hdivv x))
  have hu (x : Lattice) : u x =
      action (convKer G) f₀ x + action right v x - action right w x := by
    calc
      _ = action (kerMul (convKer G) W) u x := by rw [hGWinv, action_one]
      _ = action (convKer G) (action W u) x := action_assoc hG hW hUn hU x
      _ = _ := by
        rw [show action W u = fun x => f₀ x + action (kerT difference) v x -
          action (kerT difference) w x from funext hWact]
        rw [action_sub_fun hG hsum hdivw, action_add_fun hG hres hdivv,
          ← action_assoc hG rowMass_transpose_difference hVn hV,
          ← action_assoc hG rowMass_transpose_difference (by positivity) hw]
  refine ⟨hu, fun e => ?_⟩
  have hGf (x : Lattice) : |action (convKer G) f₀ x| ≤
      rG*(F+|((g.L : ℝ)^2)⁻¹| *U+rQ*U) :=
    action_sup hG (by positivity) hres x
  have hRV (x : Lattice) : |action right v x| ≤ (rG*4)*V :=
    action_sup hright hVn hV x
  have hRW (x : Lattice) : |action right w x| ≤ (rG*4)*(rJ*(2*U)) :=
    action_sup hright (by positivity) hw x
  have hsum' (x : Lattice) : |action (convKer G) f₀ x+action right v x| ≤
      rG*(F+|((g.L : ℝ)^2)⁻¹| *U+rQ*U)+(rG*4)*V :=
    (abs_add_le _ _).trans (add_le_add (hGf x) (hRV x))
  change grad u e = action (kerMul difference (convKer G)) f₀ e +
    action (kerMul difference right) v e - action (kerMul difference right) w e
  calc
    _ = action difference u e := (difference_action u e).symm
    _ = action difference (fun x => action (convKer G) f₀ x +
          action right v x - action right w x) e :=
      congrArg (fun q => action difference q e) (funext hu)
    _ = _ := by
      rw [action_sub_fun rowMass_difference hsum' hRW,
        action_add_fun rowMass_difference hGf hRV,
        ← action_assoc rowMass_difference hG (by positivity) hres,
        ← action_assoc rowMass_difference hright hVn hV,
        ← action_assoc rowMass_difference hright (by positivity) hw]

end
end SigmaModel.PredSup



