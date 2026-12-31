module

public import YMFlow.M3.Proofs.FieldEnergyS.DKer
public import YMFlow.Lib.Taylor.Taylor21

/-!
# l.fieldenergy, stage A3: the derivatives `𝒟_B` of `A ↦ 𝒟_U(A)` along a slice

At `U = exp(B)` the kernel `𝒟_U(A)(i,φ)` is `g(A_e, B_e)` with `e` the link of `i` and
`g(a, β) = ⟨u_α, ∂_s log(exp(-sψ_x) exp(a) exp(β) exp(sψ_y) exp(-β))|_{s=0}⟩`, which is smooth near `(0, 0)`
(the logarithm series near one, `Lib.Taylor.contDiffAt_dS`). So `𝒟_B(i,φ)` (`gaugeDDerivZ`) is an iterated derivative
of `g(·, B_e)` at `0`, in the directions of the labels at `e` (and `0` at the others), and it is smooth in `B` along
every slice.
-/

@[expose] public section

noncomputable section

open scoped ENNReal Classical Matrix.Norms.Frobenius Topology
open Filter

namespace YMFlow.M3.Proofs.FieldEnergyS

variable {N : ℕ}

/-- The product under the logarithm in `gaugeDerivD`, at `A_e = a`, `U_e = exp(β)`, the parameter `s`. -/
def dP (u v : Lie N) (p : ℝ × (Lie N × Lie N)) : SU N :=
  expSU ((-p.1) • u) * (expSU p.2.1 * expSU p.2.2) * (expSU ((-p.1) • v))⁻¹ * (expSU p.2.2)⁻¹

/-- Its matrix. -/
def dPm (u v : Lie N) (p : ℝ × (Lie N × Lie N)) : YMFlow.Lib.SUChart.Mat N :=
  NormedSpace.exp (((-p.1) • u).mat) * (NormedSpace.exp p.2.1.mat * NormedSpace.exp p.2.2.mat) *
    NormedSpace.exp ((-((-p.1) • v)).mat) * NormedSpace.exp ((-p.2.2).mat)

theorem dP_mat (u v : Lie N) (p : ℝ × (Lie N × Lie N)) : ((dP u v p : SU N) : YMFlow.Lib.SUChart.Mat N) = dPm u v p := by
  simp only [dP, YMFlow.Lib.SUChart.expSU_inv_F2_5]; rfl

theorem contDiff_dPm (u v : Lie N) : ContDiff ℝ ⊤ (dPm u v) := by
  have hL : ∀ F : ℝ × (Lie N × Lie N) → Lie N, ContDiff ℝ ⊤ F →
      ContDiff ℝ ⊤ (fun p => NormedSpace.exp ((F p).mat)) := fun F hF =>
    YMFlow.Lib.SUChart.contDiff_exp_mat.comp ((YMFlow.Lib.SUChart.iota N).contDiff.comp hF)
  unfold dPm
  refine (((hL _ ?_).mul ((hL _ ?_).mul (hL _ ?_))).mul (hL _ ?_)).mul (hL _ ?_)
  · exact contDiff_fst.neg.smul contDiff_const
  · exact contDiff_snd.fst
  · exact contDiff_snd.snd
  · exact (contDiff_fst.neg.smul contDiff_const).neg
  · exact contDiff_snd.snd.neg

theorem dPm_zero (u v : Lie N) : dPm u v 0 = 1 := by
  simp [dPm, YMFlow.Lib.SUChart.mat_zero]

/-- The logarithm of the product, through the logarithm series. -/
def dPsi (u v : Lie N) (p : ℝ × (Lie N × Lie N)) : Lie N := YMFlow.Lib.SUChart.skewL N (logSeries (dPm u v p))

theorem logSU_dP (u v : Lie N) (p : ℝ × (Lie N × Lie N)) : logSU (dP u v p) = dPsi u v p := by
  rw [dPsi, ← dP_mat]; rfl

theorem contDiffAt_dPsi (u v : Lie N) : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (dPsi u v) 0 := by
  obtain ⟨O, _, h1O, hO⟩ := YMFlow.Lib.Taylor.exists_good_nhd (N := N)
  have hl : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (logSeries : YMFlow.Lib.SUChart.Mat N → YMFlow.Lib.SUChart.Mat N) (dPm u v 0) := by
    rw [dPm_zero]; exact (hO 1 h1O).1
  exact (YMFlow.Lib.SUChart.skewL N).contDiff.contDiffAt.comp _
    (hl.comp _ ((contDiff_dPm u v).contDiffAt.of_le le_top))

/-- The kernel `g(a, β)` of `𝒟_{exp β}(a)` at one link. -/
def gK (u v Y : Lie N) (q : Lie N × Lie N) : ℝ := inner ℝ Y (deriv (fun s => logSU (dP u v (s, q))) 0)

theorem contDiffAt_gK (u v Y : Lie N) (n : ℕ) : ContDiffAt ℝ n (gK u v Y) 0 := by
  have h := YMFlow.Lib.Taylor.contDiffAt_dS (contDiffAt_dPsi u v) n
  have e : gK u v Y = fun q => inner ℝ Y (deriv (fun s => dPsi u v (s, q)) 0) := by
    funext q; simp only [gK, logSU_dP]
  rw [e]
  exact (innerSL ℝ Y).contDiff.contDiffAt.comp _ h

theorem dPm_zero_at (u v β : Lie N) : dPm u v (0, (0, β)) = 1 := by
  have h : NormedSpace.exp β.mat * NormedSpace.exp (-β).mat = 1 :=
    congrArg (fun V : SU N => ((V : SU N) : YMFlow.Lib.SUChart.Mat N)) (YMFlow.Lib.SUChart.expSU_mul_neg β)
  simp only [dPm, neg_zero, zero_smul, YMFlow.Lib.SUChart.mat_zero, NormedSpace.exp_zero, one_mul, mul_one, neg_zero]
  exact h

theorem contDiffAt_dPsi_at (u v β : Lie N) :
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (dPsi u v) (0, (0, β)) := by
  obtain ⟨O, _, h1O, hO⟩ := YMFlow.Lib.Taylor.exists_good_nhd (N := N)
  have hl : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (logSeries : YMFlow.Lib.SUChart.Mat N → YMFlow.Lib.SUChart.Mat N) (dPm u v (0, (0, β))) := by
    rw [dPm_zero_at]; exact (hO 1 h1O).1
  exact (YMFlow.Lib.SUChart.skewL N).contDiff.contDiffAt.comp _
    (hl.comp _ ((contDiff_dPm u v).contDiffAt.of_le le_top))

/-- The partial derivative in `s` at `s = 0` of a function smooth at `(0, q₀)` is smooth at `q₀`. -/
theorem contDiffAt_dS_at {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : ℝ × E → F} {q₀ : E} (hf : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f (0, q₀)) (n : ℕ) :
    ContDiffAt ℝ n (fun q : E => deriv (fun s => f (s, q)) 0) q₀ := by
  set f' : ℝ × E → F := fun p => f (p.1, p.2 + q₀) with hf'
  have hm : ContDiff ℝ ⊤ (fun p : ℝ × E => (p.1, p.2 + q₀)) := contDiff_fst.prodMk (contDiff_snd.add contDiff_const)
  have h0 : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f' (0, 0) := by
    have : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f ((fun p : ℝ × E => (p.1, p.2 + q₀)) (0, 0)) := by
      simpa using hf
    exact ContDiffAt.comp (g := f) (f := fun p : ℝ × E => (p.1, p.2 + q₀)) _ this (hm.contDiffAt.of_le le_top)
  have h1 := YMFlow.Lib.Taylor.contDiffAt_dS h0 n
  have h2 : ContDiffAt ℝ n (fun q : E => q - q₀) q₀ := (contDiff_id.sub contDiff_const).contDiffAt
  have h1' : ContDiffAt ℝ n (fun Y : E => deriv (fun s => f' (s, Y)) 0) ((fun q : E => q - q₀) q₀) := by
    simpa using h1
  have h3 := ContDiffAt.comp (g := fun Y : E => deriv (fun s => f' (s, Y)) 0) (f := fun q : E => q - q₀) q₀ h1' h2
  refine h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => ?_)
  simp [hf']

theorem contDiffAt_gK_at (u v Y β : Lie N) (n : ℕ) : ContDiffAt ℝ n (gK u v Y) (0, β) := by
  have h := contDiffAt_dS_at (q₀ := ((0 : Lie N), β)) (contDiffAt_dPsi_at u v β) n
  have e : gK u v Y = fun q => inner ℝ Y (deriv (fun s => dPsi u v (s, q)) 0) := by
    funext q; simp only [gK, logSU_dP]
  rw [e]
  exact (innerSL ℝ Y).contDiff.contDiffAt.comp _ h

/-- `𝒟_{exp B}(A)(i,φ) = g(A_e, B_e)`. -/
theorem gaugeDKer_eq_gK (i : FLab N) (φ : GLab N) : ∃ u v : Lie N, ∀ B A : Field ℤ (Lie N),
    gaugeDKer (expField B) A i φ = gK u v (lieBasis N i.2) (A i.1, B i.1) :=
  ⟨_, _, fun _ _ => rfl⟩

/-- The iterated derivative of `a ↦ g(a, β)` at `0` is that of `g` at `(0, β)` in the first slot. -/
theorem iter_partial {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E × F → ℝ} {β : F} {l : ℕ} (hg : ContDiffAt ℝ l g (0, β)) (w : Fin l → E) :
    iteratedFDeriv ℝ l (fun a => g (a, β)) 0 w = iteratedFDeriv ℝ l g (0, β) fun r => (w r, 0) := by
  set h : E × F → ℝ := fun z => g (z + (0, β)) with hh
  have e1 : (fun a => g (a, β)) = h ∘ ContinuousLinearMap.inl ℝ E F := by
    funext a; simp [hh]
  have hc : ContDiffAt ℝ l h (ContinuousLinearMap.inl ℝ E F 0) := by
    have h0 : ContinuousLinearMap.inl ℝ E F 0 + ((0 : E), β) = ((0 : E), β) := by simp
    have hg' : ContDiffAt ℝ l g (ContinuousLinearMap.inl ℝ E F 0 + ((0 : E), β)) := by rw [h0]; exact hg
    exact hg'.comp (ContinuousLinearMap.inl ℝ E F 0) ((contDiff_id.add contDiff_const).contDiffAt)
  rw [e1, YMFlow.Lib.Critical.iteratedFDeriv_comp_right_at _ hc]
  have e2 : iteratedFDeriv ℝ l h = fun z => iteratedFDeriv ℝ l g (z + (0, β)) :=
    iteratedFDeriv_comp_add_right' l ((0 : E), β)
  simp [e2]

/-- **`𝒟_B` at `U = exp(B)`**: the iterated derivative of `g(·, B_e)` at `0` in the directions of the labels at
the link `e` of `i` (and `0` at the other labels). -/
theorem gaugeDDerivZ_eq {u v Y : Lie N} {i : FLab N} {φ : GLab N}
    (hK : ∀ B A : Field ℤ (Lie N), gaugeDKer (expField B) A i φ = gK u v Y (A i.1, B i.1)) {l : ℕ}
    (js : Fin l → FLab N) {B : Field ℤ (Lie N)} (hc : ContDiffAt ℝ l (fun a => gK u v Y (a, B i.1)) 0) :
    gaugeDDerivZ (expField B) js i φ = iteratedFDeriv ℝ l (fun a => gK u v Y (a, B i.1)) 0
      (fun r => if (js r).1 = i.1 then lieBasis N (js r).2 else 0) := by
  set Λ := YMFlow.Lib.Critical.slE (fun r => (js r).1) (fun r => lieBasis N (js r).2) i.1 with hΛ
  have e1 : (fun t : Fin l → ℝ => gaugeDKer (expField B)
      (0 + ∑ r, t r • atLink ((fun r => (js r).1) r) ((fun r => lieBasis N (js r).2) r)) i φ) =
      (fun a => gK u v Y (a, B i.1)) ∘ Λ := by
    funext t; rw [hK, Function.comp_apply, hΛ, YMFlow.Lib.Critical.slE_apply, zero_add]
  have hc' : ContDiffAt ℝ l (fun a => gK u v Y (a, B i.1)) (Λ 0) := by rw [map_zero]; exact hc
  unfold gaugeDDerivZ dirDeriv
  rw [e1, YMFlow.Lib.Critical.iteratedFDeriv_comp_right_at Λ hc', map_zero, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  congr 1
  funext r
  rw [hΛ, YMFlow.Lib.Critical.slE_apply, Finset.sum_apply, Finset.sum_eq_single r]
  · by_cases h : (js r).1 = i.1
    · simp [atLink, h]
    · simp [atLink, h, Ne.symm h]
  · intro r' _ hr'; simp [hr']
  · simp

/-- **`𝒟_B` along a slice is smooth at `0`.** -/
theorem contDiffAt_dder {k l : ℕ} (es : Fin k → Link ℤ) (Ys : Fin k → Lie N) (js : Fin l → FLab N)
    (i : FLab N) (φ : GLab N) (n : ℕ) :
    ContDiffAt ℝ n (fun t => gaugeDDerivZ (expField (sl es Ys t)) js i φ) 0 := by
  obtain ⟨u, v, hK⟩ := gaugeDKer_eq_gK i φ
  have hg : ContDiffAt ℝ (n + l : ℕ) (gK u v (lieBasis N i.2)) 0 := contDiffAt_gK u v _ (n + l)
  have hpath : ContDiff ℝ ⊤ (fun t : Fin k → ℝ => ((0 : Lie N), YMFlow.Lib.Critical.slE es Ys i.1 t)) :=
    contDiff_const.prodMk (YMFlow.Lib.Critical.slE es Ys i.1).contDiff
  have hev : ∀ᶠ t in 𝓝 (0 : Fin k → ℝ),
      ContDiffAt ℝ l (gK u v (lieBasis N i.2)) ((0 : Lie N), YMFlow.Lib.Critical.slE es Ys i.1 t) := by
    have h1 : ∀ᶠ z in 𝓝 (0 : Lie N × Lie N), ContDiffAt ℝ l (gK u v (lieBasis N i.2)) z :=
      (hg.of_le (by exact_mod_cast Nat.le_add_left l n)).eventually (by simp)
    have h0 : ((0 : Lie N), YMFlow.Lib.Critical.slE es Ys i.1 0) = 0 := by simp
    rw [← h0] at h1
    exact hpath.continuous.continuousAt.eventually h1
  have key : ∀ t, ContDiffAt ℝ l (gK u v (lieBasis N i.2)) ((0 : Lie N), YMFlow.Lib.Critical.slE es Ys i.1 t) →
      gaugeDDerivZ (expField (sl es Ys t)) js i φ =
        iteratedFDeriv ℝ l (gK u v (lieBasis N i.2)) ((0 : Lie N), YMFlow.Lib.Critical.slE es Ys i.1 t)
          fun r => (if (js r).1 = i.1 then lieBasis N (js r).2 else 0, 0) := by
    intro t ht
    have hc : ContDiffAt ℝ l (fun a => gK u v (lieBasis N i.2) (a, sl es Ys t i.1)) 0 := by
      have e : sl es Ys t i.1 = YMFlow.Lib.Critical.slE es Ys i.1 t := sl_apply es Ys t i.1
      rw [e]
      have hp : ContDiffAt ℝ l (fun a : Lie N => (a, YMFlow.Lib.Critical.slE es Ys i.1 t)) (0 : Lie N) :=
        contDiffAt_id.prodMk contDiffAt_const
      exact ContDiffAt.comp (g := gK u v (lieBasis N i.2)) (0 : Lie N) ht hp
    refine (gaugeDDerivZ_eq (B := sl es Ys t) hK js hc).trans ?_
    have e : sl es Ys t i.1 = YMFlow.Lib.Critical.slE es Ys i.1 t := sl_apply es Ys t i.1
    rw [e]
    exact iter_partial ht _
  have heq : (fun t => gaugeDDerivZ (expField (sl es Ys t)) js i φ) =ᶠ[𝓝 0]
      fun t => iteratedFDeriv ℝ l (gK u v (lieBasis N i.2)) ((0 : Lie N), YMFlow.Lib.Critical.slE es Ys i.1 t)
        fun r => (if (js r).1 = i.1 then lieBasis N (js r).2 else 0, 0) := by
    filter_upwards [hev] with t ht
    exact key t ht
  refine ContDiffAt.congr_of_eventuallyEq ?_ heq
  have h2 : ContDiffAt ℝ n (iteratedFDeriv ℝ l (gK u v (lieBasis N i.2))) ((0 : Lie N), YMFlow.Lib.Critical.slE es Ys i.1 0) := by
    have : ((0 : Lie N), YMFlow.Lib.Critical.slE es Ys i.1 0) = 0 := by simp
    rw [this]
    exact hg.iteratedFDeriv_right (by exact_mod_cast le_rfl)
  have h3 : ContDiffAt ℝ n (fun t => iteratedFDeriv ℝ l (gK u v (lieBasis N i.2)) ((0 : Lie N), YMFlow.Lib.Critical.slE es Ys i.1 t))
      (0 : Fin k → ℝ) :=
    ContDiffAt.comp (g := iteratedFDeriv ℝ l (gK u v (lieBasis N i.2))) (0 : Fin k → ℝ) h2
      (hpath.contDiffAt.of_le le_top)
  exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin l => Lie N × Lie N) ℝ
    fun r => (if (js r).1 = i.1 then lieBasis N (js r).2 else 0, 0)).contDiff.contDiffAt.comp
    (0 : Fin k → ℝ) h3

/-- `𝒟_B` at every `U = exp(B)`. -/
theorem gaugeDDerivZ_eq' {u v Y : Lie N} {i : FLab N} {φ : GLab N}
    (hK : ∀ B A : Field ℤ (Lie N), gaugeDKer (expField B) A i φ = gK u v Y (A i.1, B i.1)) {l : ℕ}
    (js : Fin l → FLab N) (B : Field ℤ (Lie N)) :
    gaugeDDerivZ (expField B) js i φ = iteratedFDeriv ℝ l (fun a => gK u v Y (a, B i.1)) 0
      (fun r => if (js r).1 = i.1 then lieBasis N (js r).2 else 0) := by
  refine gaugeDDerivZ_eq hK js ?_
  exact ContDiffAt.comp (g := gK u v Y) (0 : Lie N) (contDiffAt_gK_at u v Y (B i.1) l)
    (contDiffAt_id.prodMk contDiffAt_const)

/-- **Locality of `𝒟_B`**: it vanishes unless every label of `B` sits at the link of `i`. -/
theorem gaugeDDerivZ_eq_zero_of_ne {l : ℕ} (js : Fin l → FLab N) (i : FLab N) (φ : GLab N) (B : Field ℤ (Lie N))
    {r₀ : Fin l} (hr : (js r₀).1 ≠ i.1) : gaugeDDerivZ (expField B) js i φ = 0 := by
  obtain ⟨u, v, hK⟩ := gaugeDKer_eq_gK i φ
  rw [gaugeDDerivZ_eq' hK js B]
  exact ContinuousMultilinearMap.map_coord_zero _ r₀ (by simp [hr])

/-- `𝒟_B(i,φ) = 0` when `φ` is not at an end of the link of `i`. -/
theorem gaugeDDerivZ_eq_zero_of_not_mem {l : ℕ} (js : Fin l → FLab N) (i : FLab N) {φ : GLab N} (hφ : φ ∉ ends i)
    (U : Field ℤ (SU N)) : gaugeDDerivZ U js i φ = 0 := by
  unfold gaugeDDerivZ dirDeriv
  have : (fun t : Fin l → ℝ => gaugeDKer U (0 + ∑ r, t r • atLink ((fun r => (js r).1) r)
      ((fun r => lieBasis N (js r).2) r)) i φ) = fun _ => 0 :=
    funext fun t => dker_eq_zero_of_not_mem U _ i hφ
  rw [this]
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · simp
  · rw [iteratedFDeriv_const_of_ne hl.ne']; rfl

end YMFlow.M3.Proofs.FieldEnergyS
