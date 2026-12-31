module

public import YMFlow.M1.Proofs.Stability.Delta
public import YMFlow.M1.Proofs.Stability.Induct
public import YMFlow.M1.Proofs.Stability.Third
import YMFlow.Lib.Misc.Misc13

/-!
# Stability: the bound of `K̂̃_m - K̂_m` on the cube minus the origin
-/

public section

namespace YMFlow.M1.Stability

open YMFlow Matrix
open YMFlow.Stability (epsI accum Body)
open scoped ENNReal

theorem epsI_ne_top_of_accum (p : BlockParams) (hb : 0 < p.b) (Kt : ℕ → Kern) (m : ℕ)
    (hacc : accum p Kt m ≠ ⊤) {i : ℕ} (hi : i < m) : epsI p Kt i ≠ ⊤ := by
  intro htop
  have h1 : ENNReal.ofReal (((p.b : ℝ)⁻¹) ^ (2 * (m - 1 - i))) * epsI p Kt i ≤ accum p Kt m := by
    unfold accum
    exact Finset.single_le_sum (f := fun i => ENNReal.ofReal (((p.b : ℝ)⁻¹) ^ (2 * (m - 1 - i))) *
      epsI p Kt i) (fun _ _ => zero_le) (Finset.mem_range.2 hi)
  rw [htop, ENNReal.mul_top] at h1
  · exact hacc (top_le_iff.1 h1)
  · have : (0 : ℝ) < ((p.b : ℝ)⁻¹) ^ (2 * (m - 1 - i)) := by positivity
    simpa using this

theorem epsI_bound (p : BlockParams) (Kt : ℕ → Kern) (i : ℕ) (hne : epsI p Kt i ≠ ⊤)
    {u : Dir → ℝ} (hu : u ≠ 0) :
    mnorm ((Kt (i + 1)).symbolK u - ((Kt i).prime p).symbolK u) ≤ (epsI p Kt i).toReal * kEuc u ^ 4 := by
  have hkp := Lib.Misc.kEuc_pos hu
  have h1 : ENNReal.ofReal (mnorm ((Kt (i + 1)).symbolK u - ((Kt i).prime p).symbolK u) / kEuc u ^ 4) ≤
      epsI p Kt i := by
    unfold epsI
    exact le_iSup₂ (f := fun (k : Dir → ℝ) (_ : k ≠ 0) =>
      ENNReal.ofReal (mnorm ((Kt (i + 1)).symbolK k - ((Kt i).prime p).symbolK k) / kEuc k ^ 4)) u hu
  rw [ENNReal.ofReal_le_iff_le_toReal hne, div_le_iff₀ (by positivity)] at h1
  exact h1

theorem accum_toReal (p : BlockParams) (Kt : ℕ → Kern) (m : ℕ) (hb : 0 < p.b)
    (hfin : ∀ i < m, epsI p Kt i ≠ ⊤) :
    (accum p Kt m).toReal = ∑ i ∈ Finset.range m, ((p.b : ℝ)⁻¹) ^ (2 * (m - 1 - i)) * (epsI p Kt i).toReal := by
  unfold accum
  rw [ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  · intro i hi
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin i (Finset.mem_range.1 hi))

/-- The constant of the transverse differences. -/
@[expose] noncomputable def Aconst (η θ : ℝ) : ℝ := 16 * (η⁻¹ * (Real.pi ^ 2 / 4)) * (θ⁻¹ * (Real.pi ^ 2 / 4))

theorem transDiff_perp (hL : Legendre.Stmt) {η ν θ μ : ℝ} {X Y : Kern}
    (hX : InClass η ν X) (hY : InClass θ μ Y) (hη : 0 < η) (hν : 0 < ν) (hθ : 0 < θ) (hμ : 0 < μ)
    {k : Dir → ℝ} (hk : k ∈ kbox) (hk0 : k ≠ 0) :
    piK k * (X.transInv k - Y.transInv k) * piK k = X.transInv k - Y.transInv k := by
  obtain ⟨tx, -, -⟩ := legendre_at hL hX hη hν.le hk hk0
  obtain ⟨ty, -, -⟩ := legendre_at hL hY hθ hμ.le hk hk0
  have e1 := tx.pi_C
  have e2 := tx.C_pi
  have e3 := ty.pi_C
  have e4 := ty.C_pi
  change piOf (hvec k) * _ = _ at e1 e3
  change _ * piOf (hvec k) = _ at e2 e4
  show piOf (hvec k) * _ * piOf (hvec k) = _
  rw [Matrix.mul_sub, Matrix.sub_mul, e1, e3, e2, e4]

end YMFlow.M1.Stability
