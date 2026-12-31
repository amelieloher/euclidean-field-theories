module

public import SigmaModel.Proofs.Obs.Isometry.StepMirror
public import SigmaModel.Proofs.Obs.EdgeMap.EdgeMap

/-!
# The common preliminary step selected from EdgeMap (Isometry, L952–L988).
-/

public section
namespace SigmaModel.ObsIsometry

open ObsFold

structure StepFactory (A : ℕ → ℝ) {F : FormClass} (p : PreliminaryFamily F) where
  T : StepGrid → EdgeCoef → EdgeCoef → EdgeOf Lattice → EdgeOf Lattice → ℝ
  a : ℝ
  B : ℝ
  ell₀ : ℕ
  a_pos : 0 < a
  B_pos : 0 < B
  input : ∀ (g : StepGrid) (κ : Lattice → ℝ) (C : Lattice → Lattice → ℝ),
    g.IsRegular A → ell₀ ≤ g.side → IsForm F κ →
    IsForm F (g.nextForm C) → g.IsCovariance κ C → StepInput A p a B
  input_eq : ∀ g κ C hg he hk hk' hc,
    let s := input g κ C hg he hk hk' hc
    s.g = g ∧ s.κ = κ ∧ s.C = C ∧ s.T = T g (p.β κ) (p.β (g.nextForm C))
  mirror : ∀ g κ C, g.IsRegular A → ell₀ ≤ g.side → IsForm F κ →
    IsForm F (g.nextForm C) → g.IsCovariance κ C →
    ∀ e f, T g.swapGrid (p.β κ).swap (p.β (g.nextForm C)).swap (swapEdge e) (swapEdge f) =
      T g (p.β κ) (p.β (g.nextForm C)) e f
  diff : ∀ ell, ell₀ ≤ ell → ∃ L : ℝ, 0 ≤ L ∧ ∀ (s s' : StepInput A p a B) t,
    s.g = s'.g → s.g.side = ell → 0 ≤ t →
    s.T = T s.g s.β s.β' → s'.T = T s'.g s'.β s'.β' →
    FormDistLe s.κ s'.κ F.rate t → FormDistLe s.κ' s'.κ' F.rate t →
    KernelLe (fun e f : EdgeOf Lattice => s.g.centreDist e.1 f.1 / s.g.side)
      a (s.T-s'.T) (L*t) (L*t)

theorem exists_step_factory (A : ℕ → ℝ) {F : FormClass} (p : PreliminaryFamily F) :
    Nonempty (StepFactory A p) := by
  obtain ⟨T, a, B, ell₀, ha, hB, hT, hd⟩ := EdgeMap.proof A F p.c p.B p.c_pos p.B_pos
  let input (g : StepGrid) (κ : Lattice → ℝ) (C : Lattice → Lattice → ℝ)
      (hg : g.IsRegular A) (he : ell₀ ≤ g.side) (hk : IsForm F κ)
      (hk' : IsForm F (g.nextForm C)) (hc : g.IsCovariance κ C) :
      StepInput A p a B :=
    let h := hT g hg he κ C (p.β κ) (p.β (g.nextForm C)) hk hc
      (p.lift _ hk) (p.lift _ hk')
    { g := g, κ := κ, C := C, T := T g (p.β κ) (p.β (g.nextForm C)),
      grid := hg, form := hk, form' := hk', cov := hc,
      map_grad := h.1, map_pred := h.2.1, map_bound := h.2.2.1,
      map_shift := h.2.2.2.1, map_turn := h.2.2.2.2.1 }
  refine ⟨⟨T,a,B,ell₀,ha,hB,input,fun _ _ _ _ _ _ _ _ => ⟨rfl,rfl,rfl,rfl⟩,?_,?_⟩⟩
  · intro g κ C hg he hk hk' hc
    exact (hT g hg he κ C _ _ hk hc (p.lift _ hk) (p.lift _ hk')).2.2.2.2.2
  · intro ell he
    obtain ⟨L,hL⟩ := hd ell he
    let u := max 1 p.B
    have hu : 0 ≤ u := (by norm_num : (0:ℝ)≤1).trans (le_max_left _ _)
    refine ⟨|L| *u, mul_nonneg (abs_nonneg _) hu, ?_⟩
    intro s s' t hg hs ht hts hts' hκ hκ'
    have htu : t ≤ u*t := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (le_max_left 1 p.B) ht
    have hpu : p.B*t ≤ u*t := mul_le_mul_of_nonneg_right (le_max_right 1 p.B) ht
    have hc : s.g.IsCovariance s'.κ s'.C := hg.symm ▸ s'.cov
    have hk' : (p.β s'.κ').IsLift (s.g.nextForm s'.C) p.c p.B := by
      rw [hg]
      exact p.lift _ s'.form'
    have hh := hL s.g s.grid hs s.κ s'.κ s.C s'.C s.β s.β' s'.β s'.β' (u*t)
      s.form s'.form s.cov hc (p.lift _ s.form) (p.lift _ s'.form)
      (p.lift _ s.form') hk' (form_dist_mono hκ le_rfl htu)
      (dist_mono (p.diff _ _ t s.form s'.form hκ) le_rfl hpu)
      (dist_mono (p.diff _ _ t s.form' s'.form' hκ') le_rfl hpu)
    have h : L*(u*t) ≤ |L| *u*t := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_abs_self _) (mul_nonneg hu ht)
    rw [hts, hts', ← hg]
    exact ObsEnergy.kernel_mono hh h h

end SigmaModel.ObsIsometry
