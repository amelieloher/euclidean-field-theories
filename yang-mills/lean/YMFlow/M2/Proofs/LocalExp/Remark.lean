module

public import YMFlow.M2.Proofs.LocalExp.Core
public import YMFlow.M1.Statements.Basics
public import YMFlow.M2.Statements.Main
public import YMFlow.Lib.SUChart.SUChart08
public import YMFlow.Lib.SUChart.SUChart03
public import YMFlow.Lib.LatticeSym.LatticeSym01
public import YMFlow.Lib.Torus.Torus02
public import YMFlow.Lib.Torus.Torus12
public import YMFlow.Lib.Torus.XM1

/-!
# p.local, the remark 04:345

For a smooth gauge invariant `F` of the links of `X`: `DF(1) = 0` (`YMFlow.Lib.Torus.derivX_one_eq_zero`,
from M1 `Commutant`), and if `D^iF(1) = 0` for `1 ≤ i < k`, then `D^kF(1)` vanishes on gradients.
For the second claim, by linearity it suffices to take `φ = δ_{x₀}Y`; the gauge transformation
`exp(tφ)` acts on the chart by `Φ(a, t)`, `Φ(a, t)_e = log(exp(tY) exp(a_e))` on the links leaving `x₀`,
`log(exp(a_e) exp(-tY))` on those entering `x₀` (`Gam` of the library), and `a_e` elsewhere; `core`
gives `D^kG(0)[b, …, b, w] = 0` with `w` the gradient, and polarisation (`polarize`) the claim.
-/

public section

open Filter Topology

namespace YMFlow.M2.Proofs.LocalExp

variable {N : ℕ}

/-- The gradient direction: `Y` on the links of `X` leaving `x₀`, `-Y` on those entering `x₀`. -/
noncomputable def gdir (X : Finset (Link ℤ)) (x₀ : Pt ℤ) (Y : Lie N) : X → Lie N := fun e =>
  if e.1.1 = x₀ then Y else if e.1.tgt = x₀ then -Y else 0

/-- The action of the gauge transformation `exp(t δ_{x₀} Y)` in the chart. -/
noncomputable def phiG (X : Finset (Link ℤ)) (x₀ : Pt ℤ) (Y : Lie N) (p : (X → Lie N) × ℝ) : X → Lie N := fun e =>
  if e.1.1 = x₀ then YMFlow.Lib.SUChart.Gam (p.2 • Y, p.1 e)
  else if e.1.tgt = x₀ then YMFlow.Lib.SUChart.Gam (p.1 e, -(p.2 • Y)) else p.1 e

private theorem contDiffAt_phiG (X : Finset (Link ℤ)) (x₀ : Pt ℤ) (Y : Lie N) :
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (phiG X x₀ Y) 0 := by
  have hG : ∀ q : (X → Lie N) × ℝ → Lie N × Lie N, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q → q 0 = 0 →
      ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p => YMFlow.Lib.SUChart.Gam (q p)) 0 := by
    intro q hq hq0
    have h := YMFlow.Lib.SUChart.contDiffAt_Gam (N := N)
    rw [← hq0] at h
    exact h.comp 0 hq.contDiffAt
  have hfst : ∀ e : X, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun p : (X → Lie N) × ℝ => p.1 e :=
    fun e => (contDiff_apply ℝ (Lie N) e).comp contDiff_fst
  have hsm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun p : (X → Lie N) × ℝ => p.2 • Y :=
    contDiff_snd.smul contDiff_const
  refine contDiffAt_pi.2 fun e => ?_
  unfold phiG
  split_ifs
  · exact hG _ (hsm.prodMk (hfst e)) (by simp)
  · exact hG _ ((hfst e).prodMk hsm.neg) (by simp)
  · exact (hfst e).contDiffAt

private theorem tendsto_apply0 (X : Finset (Link ℤ)) (e : X) :
    Tendsto (fun a : X → Lie N => a e) (𝓝 0) (𝓝 0) :=
  (continuous_apply e).tendsto' 0 0 rfl

private theorem phiG_zero_right (X : Finset (Link ℤ)) (x₀ : Pt ℤ) (Y : Lie N) :
    ∀ᶠ a in 𝓝 (0 : X → Lie N), phiG X x₀ Y (a, 0) = a := by
  have h : ∀ e : X, ∀ᶠ a in 𝓝 (0 : X → Lie N), phiG X x₀ Y (a, 0) e = a e := by
    intro e
    filter_upwards [(tendsto_apply0 X e).eventually YMFlow.Lib.SUChart.Gam_right,
      (tendsto_apply0 X e).eventually YMFlow.Lib.SUChart.Gam_left] with a h1 h2
    unfold phiG
    split_ifs
    · simpa using h1
    · simpa using h2
    · rfl
  filter_upwards [Filter.eventually_all.2 h] with a ha
  exact funext ha

private theorem phiG_zero_left (X : Finset (Link ℤ)) (x₀ : Pt ℤ) (Y : Lie N) :
    ∀ᶠ t in 𝓝 (0 : ℝ), phiG X x₀ Y (0, t) = t • gdir X x₀ Y := by
  have ht1 : Tendsto (fun t : ℝ => t • Y) (𝓝 0) (𝓝 0) :=
    (continuous_id.smul continuous_const).tendsto' 0 0 (by simp)
  have ht2 : Tendsto (fun t : ℝ => -(t • Y)) (𝓝 0) (𝓝 0) :=
    (continuous_id.smul continuous_const).neg.tendsto' 0 0 (by simp)
  filter_upwards [ht1.eventually YMFlow.Lib.SUChart.Gam_left,
    ht2.eventually YMFlow.Lib.SUChart.Gam_right] with t h1 h2
  funext e
  simp only [phiG, gdir, Pi.smul_apply, Pi.zero_apply]
  split_ifs
  · exact h1
  · rw [h2, smul_neg]
  · rw [smul_zero]

private theorem phiG_inv (F : Field ℤ (SU N) → ℝ) (X : Finset (Link ℤ))
    (hdep : DependsOn F (X : Set (Link ℤ))) (hg : GaugeInv F) (x₀ : Pt ℤ) (Y : Lie N) :
    ∀ᶠ p in 𝓝 (0 : (X → Lie N) × ℝ), chart F X 1 (phiG X x₀ Y p) = chart F X 1 p.1 := by
  have hq : ∀ q : (X → Lie N) × ℝ → Lie N × Lie N, Continuous q → q 0 = 0 →
      ∀ᶠ p in 𝓝 (0 : (X → Lie N) × ℝ),
        expSU (YMFlow.Lib.SUChart.Gam (q p)) = expSU (q p).1 * expSU (q p).2 :=
    fun q hq hq0 => (hq.tendsto' 0 0 hq0).eventually YMFlow.Lib.SUChart.expSU_Gam
  have hfst : ∀ e : X, Continuous fun p : (X → Lie N) × ℝ => p.1 e :=
    fun e => (continuous_apply e).comp continuous_fst
  have hsm : Continuous fun p : (X → Lie N) × ℝ => p.2 • Y := continuous_snd.smul continuous_const
  have h1 : ∀ e : X, ∀ᶠ p in 𝓝 (0 : (X → Lie N) × ℝ),
      expSU (YMFlow.Lib.SUChart.Gam (p.2 • Y, p.1 e)) = expSU (p.2 • Y) * expSU (p.1 e) :=
    fun e => hq _ (hsm.prodMk (hfst e)) (by simp)
  have h2 : ∀ e : X, ∀ᶠ p in 𝓝 (0 : (X → Lie N) × ℝ),
      expSU (YMFlow.Lib.SUChart.Gam (p.1 e, -(p.2 • Y))) = expSU (p.1 e) * expSU (-(p.2 • Y)) :=
    fun e => hq _ ((hfst e).prodMk hsm.neg) (by simp)
  filter_upwards [Filter.eventually_all.2 h1, Filter.eventually_all.2 h2] with p hp1 hp2
  classical
  set g : Gauge ℤ N := fun x => if x = x₀ then expSU (p.2 • Y) else 1 with hgdef
  have hagree : ∀ e ∈ (X : Set (Link ℤ)), expMul (extendZero X (phiG X x₀ Y p)) 1 e =
      gaugeAct g (expMul (extendZero X p.1) 1) e := by
    intro e he
    have he' : e ∈ X := he
    simp only [expMul, extendZero, dif_pos he', gaugeAct, Pi.one_apply, mul_one, hgdef]
    have hne := YMFlow.Lib.Torus.tgt_ne e
    by_cases h0 : e.1 = x₀
    · have ht : e.tgt ≠ x₀ := fun h => hne (h.trans h0.symm)
      simp only [phiG, h0, if_true, ht, if_false, inv_one, mul_one]
      exact hp1 ⟨e, he'⟩
    · by_cases ht : e.tgt = x₀
      · simp only [phiG, h0, ht, if_true, if_false, one_mul]
        rw [hp2 ⟨e, he'⟩, YMFlow.Lib.SUChart.expSU_neg]
      · simp only [phiG, h0, ht, if_false, one_mul, inv_one, mul_one]
  unfold chart
  rw [hdep _ _ hagree, hg]

/-- The gradient of `δ_{x₀}Y`, restricted to `X`, is `-gdir`. -/
private theorem gradFin_single (X : Finset (Link ℤ)) (x₀ : Pt ℤ) (Y : Lie N) :
    (fun e : X => gradFin (Finsupp.single x₀ Y) e.1) = gdir X x₀ (-Y) := by
  funext e
  rw [gradFin_apply]
  simp only [grad, gdir, Finsupp.single_apply]
  have hne := YMFlow.Lib.Torus.tgt_ne e.1
  by_cases h0 : e.1.1 = x₀
  · have ht : e.1.tgt ≠ x₀ := fun h => hne (h.trans h0.symm)
    simp [h0, Ne.symm ht]
  · by_cases ht : e.1.tgt = x₀
    · simp [h0, ht, Ne.symm h0]
    · simp [h0, ht, Ne.symm h0, Ne.symm ht]

/-- A symmetric derivative `M = D^{n+1}G(0)` with `M[w, b, …, b] = 0` for every `b` has `M[w, ·] = 0`. -/
private theorem cons_eq_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin (n + 1) => E) ℝ)
    (hsym : ∀ (σ : Equiv.Perm (Fin (n + 1))) (v : Fin (n + 1) → E), M (v ∘ σ) = M v) (w : E)
    (hdiag : ∀ b : E, M (Fin.snoc (fun _ => b) w) = 0) (v : Fin n → E) : M (Fin.cons w v) = 0 := by
  have hdiag' : ∀ b : E, M.curryLeft w (fun _ => b) = 0 := by
    intro b
    rw [ContinuousMultilinearMap.curryLeft_apply, ← hdiag b,
      ← hsym (Equiv.swap 0 (Fin.last n)) (Fin.cons w fun _ => b)]
    congr 1
    funext j
    simp only [Function.comp]
    by_cases hj : j = Fin.last n
    · subst hj
      rw [Equiv.swap_apply_right, Fin.snoc_last, Fin.cons_zero]
    · rw [Fin.snoc, dif_pos (Fin.val_lt_last hj)]
      by_cases h0 : j = 0
      · subst h0
        rw [Equiv.swap_apply_left]
        have hn : n ≠ 0 := fun h => hj (by subst h; rfl)
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn
        subst hm
        rw [show Fin.last (m + 1) = (Fin.last m).succ from rfl, Fin.cons_succ]
        exact (cast_eq _ _).symm
      · rw [Equiv.swap_apply_of_ne_of_ne h0 hj]
        obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.2 h0
        rw [Fin.cons_succ]
        exact (cast_eq _ _).symm
  have hT := polarize (M.curryLeft w) (fun σ v => by
      rw [ContinuousMultilinearMap.curryLeft_apply, ContinuousMultilinearMap.curryLeft_apply,
        ← hsym (Equiv.Perm.decomposeFin.symm (0, σ)) (Fin.cons w v)]
      congr 1
      funext j
      refine Fin.cases ?_ (fun k => ?_) j
      · simp [Equiv.Perm.decomposeFin_symm_apply_zero]
      · simp [Equiv.Perm.decomposeFin_symm_apply_succ]) hdiag'
  have := congrArg (fun T => T v) hT
  simpa [ContinuousMultilinearMap.curryLeft_apply] using this

/-- **The second claim of the remark**: if `D^iF(1) = 0` for `1 ≤ i < k`, then `D^kF(1)` vanishes on
gradients. -/
theorem vanishesOnGrad (F : Field ℤ (SU N) → ℝ) (X : Finset (Link ℤ))
    (hdep : DependsOn F (X : Set (Link ℤ))) (hCk : IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) F X)
    (hg : GaugeInv F) (k : ℕ) (hlow : ∀ i : ℕ, 1 ≤ i → i < k → derivForm F X i = 0) :
    (derivForm F X k).VanishesOnGrad := by
  classical
  intro A i φ
  cases k with
  | zero => exact i.elim0
  | succ n =>
  set G := chart F X 1 with hGdef
  have hG : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G 0 := hCk 1
  have hlow' : ∀ i, 1 ≤ i → i ≤ n → iteratedFDeriv ℝ i G 0 = 0 :=
    fun i h1 h2 => iteratedFDeriv_eq_zero_of_derivForm F X i (hlow i h1 (by omega))
  have hsym : ∀ (σ : Equiv.Perm (Fin (n + 1))) (v : Fin (n + 1) → (X → Lie N)),
      iteratedFDeriv ℝ (n + 1) G 0 (v ∘ σ) = iteratedFDeriv ℝ (n + 1) G 0 v := fun σ v =>
    YMFlow.Lib.LatticeSym.iteratedFDeriv_comp_perm (n + 1) G 0
      (hG.of_le (by exact_mod_cast le_top)) σ v
  rw [← Finsupp.sum_single φ, Finsupp.sum, YMFlow.Lib.Torus.gradFin_sum, YMFlow.Lib.Gaussian.evalFin_update_sum]
  refine Finset.sum_eq_zero fun x₀ _ => ?_
  set Y := φ x₀
  rw [evalFin_derivForm]
  have hw := gradFin_single X x₀ Y
  have hcore : ∀ b : X → Lie N,
      iteratedFDeriv ℝ (n + 1) G 0 (Fin.snoc (fun _ => b) (gdir X x₀ (-Y))) = 0 :=
    core G hG n hlow' (phiG X x₀ (-Y)) (contDiffAt_phiG X x₀ (-Y)) (phiG_zero_right X x₀ (-Y))
      (phiG_inv F X hdep hg x₀ (-Y)) (gdir X x₀ (-Y)) (phiG_zero_left X x₀ (-Y))
  set v : Fin (n + 1) → (X → Lie N) :=
    fun j => fun e : X => Function.update A i (gradFin (Finsupp.single x₀ Y)) j e with hv
  have hvi : v i = gdir X x₀ (-Y) := by
    rw [← hw]
    funext e
    simp [hv]
  rw [← hsym (Equiv.swap 0 i) v, ← Fin.cons_self_tail (v ∘ Equiv.swap 0 i)]
  have h0 : (v ∘ Equiv.swap 0 i) 0 = gdir X x₀ (-Y) := by
    simp only [Function.comp, Equiv.swap_apply_left, hvi]
  rw [h0]
  exact cons_eq_zero _ hsym _ hcore _

/-- **The remark 04:345**, given M1 `Commutant`. -/
theorem remark (hC : _root_.YMFlow.Commutant.Stmt N) : _root_.YMFlow.M2.LocalExp.Remark N := by
  intro F X hdep hCk hg
  refine ⟨?_, fun k hk => vanishesOnGrad F X hdep hCk hg k hk⟩
  funext es
  exact YMFlow.Lib.Torus.derivForm_one_eq_zero F X
    (YMFlow.Lib.Torus.derivX_one_eq_zero hC F hg X (fun U => (hCk U).of_le (by exact_mod_cast le_top))) es

end YMFlow.M2.Proofs.LocalExp
