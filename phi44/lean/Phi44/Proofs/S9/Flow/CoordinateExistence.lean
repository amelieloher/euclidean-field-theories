module

public import Phi44.Statements.S9.TunedTori
public import Phi44.Statements.S8b.TunedMass
public import Phi44.Statements.S8a.Coordinates
public import Phi44.Statements.S7.BoundsAtEveryField
public import Phi44.Statements.S8b.Exports
public import Phi44.Statements.S7.GaussianReference
public import Phi44.Statements.S7.ReferenceAlias
public import Phi44.Statements.S8a.Reference
public import Phi44.Statements.Foundations.S1011.LevelLaw
import Phi44.Proofs.S9.Flow.TunedEntry
import Phi44.Proofs.S9.Flow.PositiveLevel
import Phi44.Proofs.S9.Flow.WindowFit
import Phi44.Proofs.S9.Flow.FittedRoots
import Phi44.Proofs.S7.Convex.Envelope

/-!
# Existence of the critical coordinate limits

Proposition 9.5 applies to every family of tuned masses and flow
coordinates. The tuned window gives uniform derivative bounds
and makes the lower slope estimate of Lemma 8.4 applicable.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped Matrix Topology

namespace Phi44.Proofs

/-- The coordinate-existence clause of Proposition 9.5. -/
public theorem criticalFlow_coordinateLimits
    (hTori : TunedTori.Stmt) (hTune : TunedMass.Stmt) (hFit : FittedEquation.Stmt)
    (hBounds : BoundsAtEveryField.Stmt) (hExports : FlowExports.Stmt)
    (hRef : GaussianReference.Stmt) (hAlias : GaussianReference.alias.Stmt)
    (hTotals : ReferenceTotals.partRef.Stmt) (hChain : LevelLawChain.Stmt) :
    TunedSetup.Eventually fun D => ∀ᶠ g in 𝓝[>] (0 : ℝ),
      ∀ (lam : ℕ → ℝ) (ν coup : ℕ → ℕ → ℝ),
        (∀ M : ℕ, 1 ≤ M → IsTunedMass D.b D.Q M D.θ g D.Cbar D.K' (lam M)) →
        (∀ M : ℕ, 1 ≤ M → ∃ r : ℕ → ℝ → ℝ,
          IsFlowCoords D.b D.Q M D.θ g (schedAt D.b M D.θ) M {lam M}
            (fun j _ => ν M j) r (fun j _ => coup M j)) →
        ∀ m : ℕ, (∃ l : ℝ, Tendsto (fun M => ν M m) atTop (𝓝 l)) ∧
          ∃ l : ℝ, Tendsto (fun M => coup M m) atTop (𝓝 l) := by
  have hEntry := criticalFlow_tuned_entry_limit hTune hTori hAlias hTotals
  unfold TunedSetup.Eventually at hEntry ⊢
  unfold TunedTori.Stmt TunedSetup.Eventually at hTori
  unfold TunedMass.Stmt at hTune
  unfold FittedEquation.Stmt at hFit
  unfold BoundsAtEveryField.Stmt at hBounds
  unfold FlowExports.Stmt at hExports
  obtain ⟨_, _, hBounds⟩ := hBounds
  obtain ⟨_, _, hExports⟩ := hExports
  have hReference := hRef
  obtain ⟨α, hα, Cref, hCref, hReference⟩ := hReference
  obtain ⟨ϱ, hTune, hBounds⟩ := (hTune.and hBounds).exists
  filter_upwards [hTune, hBounds, hTori, hEntry] with κ hTune hBounds hTori hEntry
  obtain ⟨δ, hTune, hBounds⟩ := (hTune.and hBounds).exists
  obtain ⟨Λ, hTune, hBounds⟩ := (hTune.and hBounds).exists
  have hα₁ : ∀ᶠ p : ℝ in 𝓝[>] 0, p ≤ α := nhdsWithin_le_nhds (ge_mem_nhds hα)
  have hPos : ∀ᶠ p : ℝ in 𝓝[>] 0, 0 < p := self_mem_nhdsWithin
  obtain ⟨ϱ', hTune, hBounds, hFit, hExports, hϱ', hϱ'α⟩ :=
    (hTune.and (hBounds.and (hFit.and (hExports.and (hPos.and hα₁))))).exists
  have hϱ₀ : 0 < ϱ' := hϱ'
  obtain ⟨Ch, hCh, hBounds⟩ := hBounds
  filter_upwards [hTune, hExports, hTori, hEntry, eventually_ge_atTop (3 : ℕ)] with b hTune hExports hTori hEntry hb
  intro bpos ho
  let : NeZero b := ⟨bpos.ne'⟩
  have hθ₁ : ∀ᶠ θ : ℝ in 𝓝[>] 0, θ ≤ 1 := nhdsWithin_le_nhds (ge_mem_nhds zero_lt_one)
  filter_upwards [hTune ho, hExports ho, hBounds b hb ho, hFit b hb ho, hTori bpos ho,
    hEntry bpos ho, hθ₁] with θ hTune hExports hBounds hFit hTori hEntry hθ
  obtain ⟨Λ', hTune, hBounds⟩ := (hTune.and hBounds).exists
  obtain ⟨ς, hTune, hBounds⟩ := (hTune.and hBounds).exists
  obtain ⟨Cb, _, hBounds, _⟩ := hBounds
  obtain ⟨ε₀, hε₀, hFit⟩ := hFit
  intro Q Qpos hRatio
  let : NeZero Q := ⟨Qpos.ne'⟩
  obtain ⟨K, hK, _, _, Ct, hCt, hTune⟩ :=
    ((eventually_ge_atTop (1 : ℝ)).and (hTune Q hRatio)).exists
  filter_upwards [hTune, hExports Q hRatio, hTori Q Qpos hRatio, hEntry Q Qpos hRatio]
    with Cbar hTune hExports hTori hEntry
  filter_upwards [hTune, hExports, hTori, hEntry, eventually_ge_atTop (0 : ℝ)]
    with K' hTune hExports hTori hEntry hK'
  obtain ⟨S, hS, hExports⟩ := hExports
  let B4 := max 1 Cb * K ^ 2
  let Afit := Ct * K' + (5 / 4) * Ct * Cref
  let C := Ch + 2 * B4 + 1
  have hB4 : 0 ≤ B4 := mul_nonneg (le_trans zero_le_one (le_max_left _ _)) (sq_nonneg _)
  have hAfit : 0 ≤ Afit := by dsimp only [Afit]; positivity
  have hC : 0 ≤ C := by dsimp only [C]; linarith
  have hChC : Ch ≤ C := by dsimp only [C]; linarith
  have hB4C : 2 * B4 ≤ C := by dsimp only [C]; linarith
  have hg₁ : ∀ᶠ g : ℝ in 𝓝[>] 0, g < 1 := nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one)
  have hg₂ : ∀ᶠ g : ℝ in 𝓝[>] 0, g < ε₀ / (1 + 4 * Afit + 2 * B4) :=
    nhdsWithin_le_nhds (gt_mem_nhds (div_pos hε₀ (by positivity)))
  have hsmall := hg₁.and hg₂
  filter_upwards [hTune, hExports, hTori, hEntry, self_mem_nhdsWithin, hsmall]
    with g hTune hExports hTori hEntry hg hg'
  have hg₀ : 0 < g := hg
  have heps : (1 + 4 * Afit + 2 * B4) * g ≤ ε₀ :=
    (mul_comm g _ ▸ (lt_div_iff₀ (by positivity : 0 < 1 + 4 * Afit + 2 * B4)).mp hg'.2).le
  intro lam ν coup hLam hCoords
  have hSpin := (hTori lam hLam).2
  have hRem (M : ℕ) : ∃ r : ℕ → ℝ → ℝ, ∀ _ : 1 ≤ M,
      IsFlowCoords b Q M θ g (schedAt b M θ) M {lam M}
        (fun j _ => ν M j) r (fun j _ => coup M j) := by
    by_cases hM : 1 ≤ M
    · obtain ⟨r, hr⟩ := hCoords M hM
      exact ⟨r, fun _ => hr⟩
    · exact ⟨fun _ _ => 0, fun h => (hM h).elim⟩
  choose rem hRem using hRem
  intro m
  cases m with
  | zero =>
    obtain ⟨hv, hg⟩ := hEntry lam ν coup hLam hCoords
    exact ⟨⟨1, hv⟩, hg⟩
  | succ m =>
    have hMom (M : ℕ) (hM : m + 1 ≤ M) :
        SubGaussianMoments b Q M S (lam M) g M := by
      have hM₀ : 1 ≤ M := by omega
      let s := Stop.last b θ M hM₀ hb ho hRatio.1
      exact (hExports M s (lam M) (hLam M hM₀) _ _ _ (hRem M hM₀) _ hM).2.2.1
    apply criticalFlow_positiveLevel_limit hb ho hθ hRatio hg₀ m lam (fun M => ν M (m + 1))
      (fun M => rem M (m + 1) (lam M)) (fun M => coup M (m + 1))
      hChain hRef hAlias hTotals hSpin hC hS.le (R := ϱ' / 2) (R₄ := ϱ') (by positivity) hϱ₀ hMom
    intro M hM
    have hM₀ : 1 ≤ M := by omega
    let s := Stop.last b θ M hM₀ hb ho hRatio.1
    let j := m + 1
    let N := levelSide Q b M j
    let t := schedAt b M θ j
    let H := flowEnergy b Q M (lam M) g j
    let v := ν M j
    let w := rem M j (lam M)
    let G := coup M j
    have hNeven : Even N := hRatio.2.2.1.mul_right _
    obtain ⟨l, u, hl, hu, hUnique, hInfo⟩ := (hTune M s).2 (lam M) (hLam M hM₀)
    obtain ⟨ν', r', g', hAll⟩ := hUnique.exists_isFlowCoords
    have hz : lam M ∈ Ioo l u := ⟨hl, hu⟩
    have hUser : IsCoords b j N θ t H v w G :=
      hRem M hM₀ j hM (lam M) (Set.mem_singleton _)
    have hEq : (ν' j (lam M), r' j (lam M), g' j (lam M)) = (v, w, G) :=
      (hUnique j hM (lam M) hz).unique (hAll j hM (lam M) hz) hUser
    have hve : ν' j (lam M) = v := congrArg Prod.fst hEq
    have hwe : r' j (lam M) = w := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) hEq
    have hge : g' j (lam M) = G := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) hEq
    have hi := hInfo ν' r' g' hAll
    have hWin := (hi.1 j hM).2.2.2 (lam M) hz
    rw [hve, hwe, hge] at hWin
    have hAt := hi.2.2.2.2 j hM
    rw [hve, hwe, hge] at hAt
    have hG₀ : 0 < G := hWin.2.2.2.2.1
    have hG : G ≤ 2 * g := hWin.2.2.2.2.2.1
    have hv : v ∈ Icc (3 / 4 : ℝ) (5 / 4) := by
      have hh := abs_le.mp hWin.2.2.2.2.2.2.1
      exact ⟨by linarith only [hh.1], by linarith only [hh.2]⟩
    have hPt := hBounds N hNeven j (K * Real.sqrt G) H hWin.2.1 v hUser.2.1
      t hUser.1.1 (Ct * G) (by positivity) hAt.2.1
    have h₂ (z : TorusField N) (x y : TorusSite N) :
        |hessian H z x y| ≤ C * Real.exp (-(ϱ' / 2) * torusDist x y) := by
      refine ((hPt z).2.2.2.1 x y).trans ?_
      rw [show -ϱ' * torusDist x y / 2 = -(ϱ' / 2) * torusDist x y by ring]
      exact mul_le_mul_of_nonneg_right hChC (Real.exp_pos _).le
    have h₃ (x y : TorusSite N) : ∃ B, ∀ z, |derivEntry 3 H z ![x, y, 0]| ≤ B :=
      ⟨_, fun z => (hPt z).2.2.2.2.1 _⟩
    have h₄ (z : TorusField N) (xs : Fin 4 → TorusSite N) :
        |derivEntry 4 H z xs| ≤ (B4 * G) * env ϱ' 1 xs := by
      refine ((hPt z).2.2.2.2.2.1 xs).trans ?_
      rw [mul_pow, Real.sq_sqrt hG₀.le, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg K)) hG₀.le) (convex_env_nonneg _ _)
    have h₄C : B4 * G ≤ C := by
      refine (mul_le_mul_of_nonneg_left hG hB4).trans ?_
      nlinarith only [mul_le_mul_of_nonneg_left hg'.1.le hB4, hB4C]
    have h₄ε : B4 * G ≤ ε₀ := by
      refine (mul_le_mul_of_nonneg_left hG hB4).trans ?_
      nlinarith only [heps, hg₀.le, mul_nonneg hAfit hg₀.le]
    have hBε : Afit * G ^ 2 ≤ ε₀ := by
      have hh := pow_le_pow_left₀ hG₀.le hG 2
      have hh' := mul_le_mul_of_nonneg_left hh hAfit
      have he := mul_le_mul_of_nonneg_left hg'.1.le (mul_nonneg hAfit hg₀.le)
      nlinarith only [hh', he, heps, hg₀.le, mul_nonneg hB4 hg₀.le]
    have ht : t ∈ Ioc (0 : ℝ) 1 := ⟨hUser.1.1.1, hUser.1.1.2.trans hθ⟩
    have hMass (x y : TorusSite N) :
        |refInvDerivT b j N v t x y| ≤ Cref * Real.exp (-α * torusDist x y) := by
      have hh := ((hReference b hb ho).1 N hNeven j v hUser.2.1 t ht).2.2.2.2.2.1 x y
      exact (le_add_of_nonneg_left (add_nonneg (abs_nonneg _) (abs_nonneg _))).trans hh
    have hB (x y : TorusSite N) : |coordB b j N t H v x y| ≤ ε₀ * env ϱ' 1 ![x, y] := by
      refine (criticalFlow_windowCoordB hv hϱ'α (mul_nonneg hCt.le hK') hCref.le
        hWin.2.2.2.1.2.1 hAt.2.2.1 hMass x y).trans ?_
      exact mul_le_mul_of_nonneg_right hBε (convex_env_nonneg _ _)
    obtain ⟨⟨F', _, hF'⟩, _⟩ := hFit N hNeven j t H hUser.1
      (fun u _ _ xs => criticalFlow_regular_reference_integrable hWin.2.1.2.1 (by decide) u t xs)
      v hv hB (criticalFlow_fourthGrowth hε₀.le h₄ε h₄)
    exact ⟨hUser, h₂, h₃, fun z xs => (h₄ z xs).trans
      (mul_le_mul_of_nonneg_right h₄C (convex_env_nonneg _ _)), criticalFlow_fittedSlope hF'⟩

end Phi44.Proofs
