module

public import SigmaModel.Proofs.Point.Limit.Relabel
public import SigmaModel.Proofs.Mob.Radial.TorusTranslation
public import SigmaModel.Proofs.Model.Closable.ModelClosable

/-! Translation invariance of the harmonic heat diagonal, L7712. -/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel.PointHeatProof

open PointLimit

variable {R n : ℕ} [NeZero R] {β : ℝ}

/-- Translation sends the one-site harmonic to its translated site. -/
theorem harmonic_pull (hn : 0 < n) (x y : Site R R) (l : ℕ) (i : Fin l → Fin n) :
    let μ := torusLaw β R R n
    let e : Equiv.Perm (Site R R) := (Equiv.addLeft (y - x)).symm
    ∃ h : MeasurePreserving (configEquiv e) μ μ,
      lpPull (configEquiv e) h (harmonicL2 μ l x i) = harmonicL2 μ l y i := by
  intro μ e
  have he (q : Config (Site R R) n) :
      configEquiv e q = q ∘ Equiv.addLeft (y - x) := by
    funext z
    rw [configEquiv_apply]
    rfl
  have h : MeasurePreserving (configEquiv e) μ μ := by
    rw [show (configEquiv e : Config (Site R R) n → Config (Site R R) n) = _ from funext he]
    exact MobRadialBounds.torusLaw_translate hn β (y - x)
  refine ⟨h, Lp.ext ?_⟩
  refine (lpPull_ae (configEquiv e) h _).trans ?_
  filter_upwards [(MemLp.coeFn_toLp (memLp_harmonic μ l x i)).comp_tendsto
    h.quasiMeasurePreserving.tendsto_ae, MemLp.coeFn_toLp (memLp_harmonic μ l y i)] with q hx hy
  change harmonicL2 μ l x i (configEquiv e q) = harmonicL2 μ l y i q
  change harmonicL2 μ l x i (configEquiv e q) =
    ((harmonic l (configEquiv e q x : Amb n) i : ℝ) : ℂ) at hx
  change harmonicL2 μ l y i q = ((harmonic l (q y : Amb n) i : ℝ) : ℂ) at hy
  rw [hx, hy, configEquiv_apply]
  have hexy : e.symm x = y := by
    change (y - x) + x = y
    abel
  rw [hexy]

/-- Every site has the same diagonal heat pairing, componentwise. -/
theorem heat_diagonal_eq (hn : 3 ≤ n) (hβ : 0 < β) (hR : 3 ≤ R)
    (x y : Site R R) (l : ℕ) (i : Fin l → Fin n) (t : ℝ) :
    let μ := torusLaw β R R n
    ⟪harmonicL2 μ l x i, heat μ t (harmonicL2 μ l x i)⟫_ℂ =
      ⟪harmonicL2 μ l y i, heat μ t (harmonicL2 μ l y i)⟫_ℂ := by
  intro μ
  let e : Equiv.Perm (Site R R) := (Equiv.addLeft (y - x)).symm
  obtain ⟨h, hh⟩ := harmonic_pull (β := β) (by omega : 0 < n) x y l i
  change lpPull (configEquiv e) h (harmonicL2 μ l x i) = _ at hh
  have hG := (ModelClosable.proof.1 n hn β hβ).1 R R hR hR
  calc
    _ = ⟪lpPull (configEquiv e) h (harmonicL2 μ l x i),
          lpPull (configEquiv e) h (heat μ t (harmonicL2 μ l x i))⟫_ℂ :=
      (LinearIsometryEquiv.inner_map_map _ _ _).symm
    _ = _ := by rw [heat_pull e h hG, hh]

end SigmaModel.PointHeatProof
