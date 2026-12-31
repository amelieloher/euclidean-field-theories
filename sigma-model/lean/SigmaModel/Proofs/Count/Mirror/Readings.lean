module

public import SigmaModel.Statements.Count.Intrinsic
public import SigmaModel.Defs.Reflection.PeriodLemmas
public import SigmaModel.Proofs.Exp.ReferenceWindows.Scales

/-! # Intrinsic readings under reflection (L334–L337, L6944) -/

public section

open Filter
open scoped Topology

namespace SigmaModel

namespace CountMirror

theorem gibbs_swap {G H : Type} [AddCommGroup G] [Fintype G] [AddCommGroup H] [Fintype H]
    (T : Periods G) (U : Periods H) (e : G ≃+ H)
    (he : ∀ x, e (T.proj x) = U.proj (swapAxes x))
    {n : ℕ} (β : ℝ) (q : Config H n) :
    Real.exp (-periodEnergy U.proj β q) = Real.exp (-periodEnergy T.proj β (q ∘ e)) := by
  have hs (i : Fin 2) : swapLattice.toAddMonoidHom (Bg.latticeStep i) =
      Bg.latticeStep (Equiv.swap 0 1 i) ∨
      swapLattice.toAddMonoidHom (Bg.latticeStep i) = -Bg.latticeStep (Equiv.swap 0 1 i) := by
    left
    funext j
    fin_cases i <;> fin_cases j <;> simp [swapLattice, Bg.latticeStep]
  rw [← periodEnergy_signed U.proj swapLattice.toAddMonoidHom (Equiv.swap 0 1) hs,
    periodEnergy_congr T.proj (U.proj.comp swapLattice.toAddMonoidHom) e he]

theorem observed_swap (hobs : CountObserveReflection.Stmt)
    {n : ℕ} (hn : 3 ≤ n) (X X' : TorusChain) (g : ℕ → StepGrid)
    (b b' : ℕ → ℝ) (β : ℝ) (j : ℕ)
    (hX : X.IsCompatible g j) (hX' : X'.IsCompatible (fun i => (g i).swapGrid) j)
    (e : ∀ i, X.Grp i ≃+ X'.Grp i)
    (he : ∀ i x, e i ((X.per i).proj x) = (X'.per i).proj (swapAxes x))
    (hb : ∀ i < j, b i = b' i ∧ 0 < b i) :
    ∀ V : Config (X'.Grp j) n,
      X'.observed (fun i => (g i).swapGrid) b' (X'.gibbs β) j V =
      X.observed g b (X.gibbs β) j (V ∘ e j) := by
  have h (i : ℕ) (hi : i ≤ j) :
      ∀ V : Config (X'.Grp i) n,
        X'.observed (fun i => (g i).swapGrid) b' (X'.gibbs β) i V =
        X.observed g b (X.gibbs β) i (V ∘ e i) := by
    induction i with
    | zero =>
      intro V
      exact gibbs_swap (X.per 0) (X'.per 0) (e 0) (he 0) β V
    | succ i ih =>
      intro V
      have hi' : i < j := by omega
      have hF := funext (ih hi'.le)
      have hB := hb i hi'
      simp only [TorusChain.observed, ← hB.1, hF]
      exact hobs n hn (g i) (b i) hB.2 _ _ _ _ (X.per i) (X.per (i + 1))
        (X'.per i) (X'.per (i + 1)) (e i) (e (i + 1)) (hX i hi') (hX' i hi')
        (he i) (he (i + 1)) _ V
  exact h j le_rfl

private theorem twoTilt_swap {n w : ℕ} {e v : Amb n} (h : IsFrame e v)
    (x : Site w w) (s t : ℝ) :
    twoTilt h x s t ∘ (AddEquiv.prodComm : Site w w ≃+ Site w w) =
      twoTilt h (AddEquiv.prodComm x) s t := by
  let E : Site w w ≃+ Site w w := AddEquiv.prodComm
  have hE (y : Site w w) : E (E y) = y := by cases y; rfl
  funext y
  have h0 : E y = 0 ↔ y = 0 := by
    exact map_eq_zero_iff E E.injective
  have hx : E y = x ↔ y = E x := by
    constructor
    · intro hy; rw [← hy, hE]
    · intro hy; rw [hy, hE]
  change (if E y = 0 then tilt h s else if E y = x then tilt h t else tilt h 0) =
    (if y = 0 then tilt h s else if y = E x then tilt h t else tilt h 0)
  simp only [h0, hx]

theorem reading_swap {n w : ℕ} [NeZero w] {e v : Amb n} (h : IsFrame e v)
    (f g : Config (Site w w) n → ℝ)
    (hfg : ∀ V, g V = f (V ∘ (AddEquiv.prodComm : Site w w ≃+ Site w w))) :
    countAlignedValue h g = countAlignedValue h f ∧
      countStiffnessRead h g = countStiffnessRead h f := by
  constructor
  · unfold countAlignedValue
    rw [hfg]
    rfl
  · let E : Site w w ≃+ Site w w := AddEquiv.prodComm
    have hs (x : Site w w) : sqNorm (E x) = sqNorm x := by
      cases x
      exact add_comm _ _
    unfold countStiffnessRead
    congr 1
    simp_rw [hfg, twoTilt_swap h]
    change (∑ x : Site w w, sqNorm x * deriv (fun s => deriv (fun t =>
      -Real.log (f (twoTilt h (E x) s t))) 0) 0) = _
    conv_lhs => enter [2, x]; rw [← hs x]
    exact E.toEquiv.sum_comp (fun x : Site w w => sqNorm x * deriv (fun s =>
      deriv (fun t => -Real.log (f (twoTilt h x s t))) 0) 0)

theorem height_one {n : ℕ} (s : StepScales n) (hn : 3 ≤ n) (hL : 2 ≤ s.L)
    (hH : 1 < s.H) (i : ℕ) : 1 < s.h i := by
  unfold StepScales.h stepH
  have hγ := ExpReferenceWindows.gamma_nonneg hn (show 1 ≤ s.L by omega)
  linarith [mul_nonneg hγ (Nat.cast_nonneg (α := ℝ) (s.N - i))]

theorem reading_limits (hI : CountIntrinsic.Stmt) {n L : ℕ} (hn : 3 ≤ n)
    {φ : ℝ → ℝ} {g : CountGridKind} (hg : g.sym = turnCodes)
    {T : CountTower} {Cl : StepClass} (hCl : Cl.IsValid)
    (hT : T.IsRegular g φ n L Cl) {σ : ℕ → ℕ → ℝ} {C : ℝ}
    {s : StepScales n} (hL : 2 ≤ s.L) (hH : 1 < s.H) {i : ℕ} {b : ℝ}
    (hb : s.InRange i b) {Y : BulkPart ℝ n} (hY : (T.rules Cl).BulkAt s i Y)
    (hcoef : CoefBound (T.formal.poly i) σ C)
    (f : (w : ℕ) → Config (Site (w + 3) (w + 3)) n → ℝ)
    (hf : ∀ᶠ w in atTop,
      (T.rules Cl).DensityAt s i b Y (Periods.square (w + 3) (w + 3)) (w + 3) (f w))
    {e v : Amb n} (h : IsFrame e v) :
    Tendsto (fun w => countAlignedValue h (f w)) atTop (𝓝 Y.vol) ∧
      Tendsto (fun w => countStiffnessRead h (f w)) atTop (𝓝 b) := by
  have hh := height_one s hn hL hH i
  have hlog : 0 < Real.log (s.h i) := Real.log_pos hh
  have hhp : 0 < s.h i := by linarith
  have hbp : 0 < b := lt_of_lt_of_le (by linarith) hb.1
  have hu : 0 < s.u i := by
    change 0 < Real.log (s.h i) ^ s.P / Real.sqrt (s.h i)
    positivity
  have hδ : 0 ≤ s.δ i := by
    change 0 ≤ Real.log (s.h i) ^ s.D / (s.h i) ^ 3
    positivity
  have hω : 0 ≤ s.ω i := (Real.exp_pos _).le
  have hsym : T.formal.sym = turnCodes := hT.2.2.1.trans hg
  have hYr : Y.IsRegular turnCodes 8 (s.M i) (s.u i) 64 (s.δ i) (s.ω i) := by
    simpa only [StepRules.BulkAt, CountTower.rules, FormalTower.rules, hsym] using hY
  have hf' : ∀ᶠ w in atTop, (Periods.square (w + 3) (w + 3)).IsRegularDensity
      (StepGeometry.ofRoots Cl.c₀ Cl.d Cl.R T.root) i turnCodes b (T.formal.poly i)
      Y 8 (s.M i) (s.u i) 64 (s.δ i) (s.ω i) (w + 3) (f w) := by
    simpa only [StepRules.DensityAt, CountTower.rules, FormalTower.rules,
      hT.2.2.2.c₀_eq, hsym] using hf
  have hr := (hT.2.2.2.adapted i).regular
  exact hI n hn Cl (T.form i) T.root i hCl hr.form hr.root _ σ C hcoef
    _ b _ _ _ hYr.smooth.scale_pos hbp hu hδ hω Y hYr f hf' e v h

end CountMirror
end SigmaModel
