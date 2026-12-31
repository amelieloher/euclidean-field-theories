module

public import SigmaModel.Statements.Stiff.Reference
public import SigmaModel.Proofs.Stiff.InitialGrid.Pole
import SigmaModel.Proofs.Compact.Quartic.Geometry
import SigmaModel.Proofs.Pred.Incoming.ScalarHessian

/-!
# The logarithms of the history weights

For CompactInitialGrid (P2:L2817, L2895). Linearity of the jets, the invariance and the jet bounds
of the logarithm of a history weight, and its scalar Hessian with exponentially decaying entries.
-/

public section

open SigmaModel.Compact SigmaModel.CompactQuartic

namespace SigmaModel.CompactInitialGrid

variable {R n : ℕ} [NeZero R]

theorem ext_add_mul (F G : Config (Site R R) n → ℝ) (a : ℝ) :
    normalizedExtension (fun q => F q + a * G q) =
      normalizedExtension F + a • normalizedExtension G := by
  funext p
  rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  unfold normalizedExtension
  split_ifs
  · rfl
  · simp

theorem smooth_add_mul {τ : ℝ} {F G : Config (Site R R) n → ℝ}
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension F) (ambientChart (chart τ)))
    (hG : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension G) (ambientChart (chart τ))) (a : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension (fun q => F q + a * G q))
      (ambientChart (chart τ)) := by
  rw [ext_add_mul]
  exact hF.add (hG.const_smul a)

theorem jet_add_mul {τ : ℝ} {F G : Config (Site R R) n → ℝ}
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension F) (ambientChart (chart τ)))
    (hG : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension G) (ambientChart (chart τ))) (a : ℝ)
    {q : Config (Site R R) n} (hq : q ∈ chart τ) {m : ℕ} (I : Fin m → Site R R)
    (w : Fin m → Amb n) :
    jet (fun q => F q + a * G q) q I w = jet F q I w + a * jet G q I w := by
  have hk : ((m : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.mpr le_top
  have h1 := (smooth_at_config hF hq).of_le hk
  have h2 := (smooth_at_config hG hq).of_le hk
  unfold jet
  have haG : ContDiffAt ℝ m (a • normalizedExtension G) (fun x => (q x : Amb n)) :=
    h2.const_smul a
  rw [ext_add_mul, iteratedFDeriv_add_apply h1 haG, iteratedFDeriv_const_smul_apply h2,
    add_apply, smul_apply, smul_eq_mul]

/-- The logarithm of a history weight is a smooth invariant function. -/
theorem log_invariant {τ b C c v : ℝ} {Z : Config (Site R R) n → ℝ}
    (h : InitialHistoryBound τ b C c v Z) : Invariant τ (fun q => Real.log (Z q)) := by
  obtain ⟨hpos, hs, hrot, _⟩ := h
  refine ⟨?_, fun a q hq => congrArg Real.log (hrot a q hq)⟩
  have he : normalizedExtension (fun q => Real.log (Z q)) =
      fun p => Real.log (normalizedExtension Z p) := by
    funext p
    unfold normalizedExtension
    split_ifs
    · rfl
    · exact Real.log_zero.symm
  rw [he]
  refine (hs.of_le le_rfl).log fun p hp => ?_
  obtain ⟨h0, hq⟩ := hp
  unfold normalizedExtension
  rw [dite_eq_left h0]
  exact (hpos _ hq).ne'

theorem log_jets {τ b C c v : ℝ} {Z : Config (Site R R) n → ℝ}
    (h : InitialHistoryBound τ b C c v Z) {q : Config (Site R R) n} (hq : q ∈ chart τ)
    {m : ℕ} (hm : 1 ≤ m) (hm' : m ≤ 8) (I : Fin m → Site R R) (w : Fin m → Amb n)
    (hw : ∀ j, ‖w j‖ ≤ 1) :
    |jet (fun q => Real.log (Z q)) q I w| ≤
        C * Real.exp (-c * b) * Real.exp (-v * diameter I) ∧
      ∀ q' ∈ chart τ, ∀ (j : Fin m) (l : ℕ), (∀ x, siteDist x (I j) ≤ l → q x = q' x) →
        |jet (fun q => Real.log (Z q)) q I w - jet (fun q => Real.log (Z q)) q' I w| ≤
          C * Real.exp (-c * b) * Real.exp (-v * l) := by
  have e (t : ℝ) : C * Real.exp (-c * b) * Real.exp (-v * t) =
      C * Real.exp (-c * b - v * t) := by
    rw [mul_assoc, ← Real.exp_add]
    ring_nf
  simp only [e]
  exact h.2.2.2 m hm hm' I w hw q hq

/-- What the initial step uses of the logarithm `F` of one history weight. -/
structure Hess (τ δ v : ℝ) (F : Config (Site R R) n → ℝ)
    (H : Matrix (Site R R) (Site R R) ℝ) : Prop where
  inv : Invariant τ F
  scalar : IsScalarHessian F H
  symm : H.transpose = H
  row : ∀ x, ∑ y, H x y = 0
  entry : ∀ x y, |H x y| ≤ δ * Real.exp (-v * siteDist x y)

theorem exists_hess (hR : 3 ≤ R) (hn : 3 ≤ n) {τ δ v : ℝ} (hτ : 0 < τ)
    {F : Config (Site R R) n → ℝ} (hF : Invariant τ F)
    (hj : ∀ q ∈ chart (R := R) τ, ∀ (I : Fin 2 → Site R R) (w : Fin 2 → Amb n),
      (∀ j, ‖w j‖ ≤ 1) → |jet F q I w| ≤ δ * Real.exp (-v * diameter I)) :
    ∃ H, Hess τ δ v F H := by
  obtain ⟨H, hH⟩ := exists_scalarHessian (by omega) hτ hF
  obtain ⟨hs, hr⟩ := CutScalarHessian.proof n R hn hR τ hτ F H hF.smooth hF.rot hH
  refine ⟨H, hF, hH, hs, hr, fun x y => ?_⟩
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  have hab : a ≠ b := by simp [a, b, Fin.ext_iff]
  let e : Sph n := ⟨EuclideanSpace.single a (1 : ℝ), by simp⟩
  let u : Bg.SpinTangent e := ⟨EuclideanSpace.single b (1 : ℝ), by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    simp [e, EuclideanSpace.inner_single_left, hab]⟩
  have hu : ‖(u : Amb n)‖ = 1 := by
    change ‖EuclideanSpace.single b (1 : ℝ)‖ = 1
    simp
  have h := hH e x y u u
  rw [real_inner_self_eq_norm_sq, hu, one_pow, mul_one] at h
  have hb := hj (fun _ => e) (aligned_mem_chart e hτ) ![x, y] ![(u : Amb n), (u : Amb n)]
    (fun j => by fin_cases j <;> exact hu.le)
  have hd : diameter ![x, y] = siteDist x y := by
    refine le_antisymm (diameter_pair _ x y fun i => ?_) (dist_le_diameter ![x, y] 0 1)
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr rfl
  rwa [h, hd] at hb

end SigmaModel.CompactInitialGrid
