module

public import SigmaModel.Proofs.Compact.PassExtension.Locality
public import SigmaModel.Proofs.Compact.Fold.BoxRetraction
public import SigmaModel.Proofs.Cluster.Routing.RelativeArc
public import SigmaModel.Proofs.Compact.Allocation.Product

/-! The local domination argument for CompactPassExtension, P2:L1166. -/

@[expose] public section

namespace SigmaModel.CompactPass
open Compact Bg.PathGeometry

noncomputable section

theorem guard_bounds {g : Grid} {n : ℕ} {φ : ℝ → ℝ} {τ : ℝ}
    (cτ : PassProfile (τ / 4) (τ / 2)) (cm : PassProfile (1 / 4) (1 / 2))
    (r : ℕ) (j : g.TestLabel) (q : Config g.X n) (V : Config g.Y n) :
    0 ≤ g.passGuard φ cτ cm r j q V ∧ g.passGuard φ cτ cm r j q V ≤ 1 := by
  classical
  unfold Grid.passGuard
  have hc (e : Bond g.coarse) :
      0 ≤ (if e.1 ∈ g.guardPatch r j ∧ e.tip ∈ g.guardPatch r j
        then cτ.f (chord V e) else 1) ∧
      (if e.1 ∈ g.guardPatch r j ∧ e.tip ∈ g.guardPatch r j
        then cτ.f (chord V e) else 1) ≤ 1 := by
    split
    · exact cτ.bounds _
    · norm_num
  have h₁ := Finset.prod_nonneg (s := Finset.univ) (fun e _ => (hc e).1)
  have h₂ := Finset.prod_le_one₀ (s := Finset.univ) (fun e _ => (hc e).1)
    (fun e _ => (hc e).2)
  have h₃ := Finset.prod_nonneg (s := g.guardPatch r j)
    (fun Y _ => (cm.bounds (1 - ‖g.mean φ q Y‖)).1)
  have h₄ := Finset.prod_le_one₀ (s := g.guardPatch r j)
    (fun Y _ => (cm.bounds (1 - ‖g.mean φ q Y‖)).1)
    (fun Y _ => (cm.bounds (1 - ‖g.mean φ q Y‖)).2)
  exact ⟨mul_nonneg h₁ h₃, (mul_le_mul_of_nonneg_right h₂ h₃).trans (by simpa using h₄)⟩

theorem guard_one {g : Grid} {n : ℕ} {φ : ℝ → ℝ} {τ : ℝ}
    (cτ : PassProfile (τ / 4) (τ / 2)) (cm : PassProfile (1 / 4) (1 / 2))
    (r : ℕ) (j : g.TestLabel) (q : Config g.X n) (V : Config g.Y n)
    (hV : V ∈ chart (τ / 4)) (hq : ∀ Y, 3 / 4 < ‖g.mean φ q Y‖) :
    g.passGuard φ cτ cm r j q V = 1 := by
  classical
  unfold Grid.passGuard
  have hc (e : Bond g.coarse) : cτ.f (chord V e) = 1 := cτ.one _ (hV e).le
  have hm (Y : g.Y) : cm.f (1 - ‖g.mean φ q Y‖) = 1 :=
    cm.one _ (by linarith [hq Y])
  simp [hc, hm]

theorem guard_nonzero {g : Grid} {n : ℕ} {φ : ℝ → ℝ} {τ : ℝ}
    (cτ : PassProfile (τ / 4) (τ / 2)) (cm : PassProfile (1 / 4) (1 / 2))
    (r : ℕ) (j : g.TestLabel) (q : Config g.X n) (V : Config g.Y n)
    (h : g.passGuard φ cτ cm r j q V ≠ 0) :
    (∀ e : Bond g.coarse, e.1 ∈ g.guardPatch r j → e.tip ∈ g.guardPatch r j →
      chord V e < τ / 2) ∧
      ∀ Y ∈ g.guardPatch r j, 1 / 2 < ‖g.mean φ q Y‖ := by
  classical
  unfold Grid.passGuard at h
  rw [mul_ne_zero_iff, Finset.prod_ne_zero_iff, Finset.prod_ne_zero_iff] at h
  constructor
  · intro e he ht
    have hn := h.1 e (Finset.mem_univ e)
    rw [ite_eq_left ⟨he,ht⟩] at hn
    by_contra! hf
    exact hn (cτ.zero _ hf)
  · intro Y hY
    by_contra! hf
    exact h.2 Y hY (cm.zero _ (by linarith))

/-- A map into the local square preserving the chart if the edges inside it are short. -/
theorem RawData.retract {g : Grid} {n : ℕ} (D : RawData g n) (j : g.TestLabel)
    (hsize : 100 * (D.M + D.j₀ + D.d.rcut + 1) ≤ g.coarse) :
    ∃ f : g.Y → g.Y, (∀ Y, f Y ∈ D.patch j) ∧
      (∀ Y ∈ D.patch j, f Y = Y) ∧
      ∀ (V : Config g.Y n) (τ : ℝ), 0 < τ →
        (∀ e : Bond g.coarse, e.1 ∈ D.patch j → e.tip ∈ D.patch j →
          chord V e < τ) → V ∘ f ∈ chart τ := by
  obtain ⟨f, hf, hfix, hstep, _⟩ :=
    CompactBoxRetraction.proof g.coarse D.legal.1 (g.testCentre j) D.radius
      (Or.inl (by unfold RawData.radius; omega))
  refine ⟨f, hf, hfix, ?_⟩
  intro V τ hτ hV e
  have hd : siteDist (f e.1) (f e.tip) ≤ 1 := hstep e.1 e.2
  by_cases he : f e.1 = f e.tip
  · simpa [chord, Function.comp_apply, he] using hτ
  · have hdist : siteDist (f e.1) (f e.tip) = 1 := by
      have hne : siteDist (f e.1) (f e.tip) ≠ 0 := fun h =>
        he ((dist_zero_iff _ _).mp h)
      omega
    obtain ⟨i, hi⟩ | ⟨i, hi⟩ := ScreenRouting.unit_bond hdist
    · have h := hV (f e.1, i) (hf _) (by
        change f e.1 + step _ _ i ∈ D.patch j
        rw [← hi]
        exact hf _)
      change ‖(V (f e.1) : Amb n) - (V (f e.1 + step _ _ i) : Amb n)‖ < τ at h
      change ‖(V (f e.1) : Amb n) - (V (f e.tip) : Amb n)‖ < τ
      rwa [hi]
    · have h := hV (f e.tip, i) (hf _) (by
        change f e.tip + step _ _ i ∈ D.patch j
        rw [← hi]
        exact hf _)
      change ‖(V (f e.tip) : Amb n) - (V (f e.tip + step _ _ i) : Amb n)‖ < τ at h
      change ‖(V (f e.1) : Amb n) - (V (f e.tip) : Amb n)‖ < τ
      rw [norm_sub_rev, hi]
      exact h

def RawData.fill {g : Grid} {n : ℕ} (D : RawData g n) (j : g.TestLabel)
    (x : g.X) : g.X := if g.index x ∈ D.patch j then x else 0

theorem RawData.fill_mean {g : Grid} {n : ℕ} (D : RawData g n) (j : g.TestLabel)
    (hL : 10 ≤ g.L) (hφ : IsBump D.φ) (q : Config g.X n) (Y : g.Y) :
    g.mean D.φ (q ∘ D.fill j) Y = if Y ∈ D.patch j then g.mean D.φ q Y
      else (q 0 : Amb n) := by
  by_cases hY : Y ∈ D.patch j
  · rw [ite_eq_left hY]
    apply mean_agree
    intro x hx
    simp [RawData.fill, hx, hY]
  · rw [ite_eq_right hY]
    calc
      _ = g.mean D.φ (fun _ => q 0) Y := by
        apply mean_agree
        intro x hx
        simp [RawData.fill, hx, hY]
      _ = _ := by
        rw [Grid.mean, ← Finset.sum_smul, CompactMargins.Q_sum g D.legal hL hφ, one_smul]

theorem RawData.raw_bounds {g : Grid} {n : ℕ} (D : RawData g n) (hn : 3 ≤ n)
    (hL : 10 ≤ g.L) (hφ : IsBump D.φ) (hd : D.d.Valid) (hA : D.A.Bounds)
    (hsize : 100 * (D.M + D.j₀ + D.d.rcut + 1) ≤ g.coarse)
    (hdom : ∀ V ∈ chart (D.d.τ / 2), ∀ q : Config g.X n,
      (∀ Y, 1 / 2 < ‖g.mean D.φ q Y‖) → D.A.Dominates D.φ D.d q V (D.S V))
    (cτ : PassProfile (D.d.τ / 4) (D.d.τ / 2)) (cm : PassProfile (1 / 4) (1 / 2))
    (b θ : ℝ) (hb : 0 < b) (hθ : 1 / 2 ≤ θ) (hθ' : θ ≤ 2)
    (j : g.TestLabel) (q : Config g.X n) (V : Config g.Y n)
    (hguard : g.passGuard D.φ cτ cm (passRadius D.M D.j₀ D.d.rcut) j q V ≠ 0) :
    0 ≤ D.A.pass D.φ D.d b θ q V (D.S V) j ∧
      D.A.pass D.φ D.d b θ q V (D.S V) j ≤ 1 := by
  obtain ⟨hV,hq⟩ := guard_nonzero cτ cm _ j q V hguard
  obtain ⟨f, _, hfix, hchart⟩ := D.retract j hsize
  let V' := V ∘ f
  let q' := q ∘ D.fill j
  have hV' : V' ∈ chart (D.d.τ / 2) :=
    hchart V _ (by have := hd.2.2.2.2.1; positivity)
      (fun e he ht => hV e (D.patch_guard j he) (D.patch_guard j ht))
  have hq' : ∀ Y, 1 / 2 < ‖g.mean D.φ q' Y‖ := by
    intro Y
    rw [D.fill_mean j hL hφ q Y]
    split
    · rename_i hY
      exact hq Y (D.patch_guard j hY)
    · simp
      norm_num
  rw [D.raw_agree b θ j q q' V V'
    (fun x hx => by simp [q', RawData.fill, hx])
    (fun Y hY => by simp [V', hfix Y hY])]
  exact (CompactAllocate.proof n hn g D.φ D.d hd D.A q' V' (D.S V') hA
    (fun Y => norm_ne_zero_iff.mp (by have := hq' Y; linarith))
    (hdom V' hV' q' hq') b θ hb hθ hθ').1 j

end
end SigmaModel.CompactPass

