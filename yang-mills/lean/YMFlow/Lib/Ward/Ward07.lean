module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.InnerProductSpace.Trace
public import YMFlow.M3.Statements.Common
public import YMFlow.Lib.Misc.Misc04
public import YMFlow.Lib.Misc.Misc05
public import YMFlow.Lib.Misc.Misc06
public import YMFlow.Lib.Misc.Misc09
public import YMFlow.Lib.Misc.Misc14
public import YMFlow.Lib.Misc.Misc28
public import YMFlow.Lib.OneStep.OneStep08
public import YMFlow.Lib.SUChart.SUChart01
public import YMFlow.Lib.SUChart.SUChart02
public import YMFlow.Lib.SUChart.SUChart03
public import YMFlow.Lib.SUChart.SUChart05
public import YMFlow.Lib.SUChart.SUChart06
public import YMFlow.Lib.SUChart.SUChart08
public import YMFlow.Lib.SUChart.SUChart12
public import YMFlow.Lib.Taylor.Taylor03
public import YMFlow.Lib.Taylor.Taylor07
public import YMFlow.Lib.Taylor.Taylor08
public import YMFlow.Lib.Taylor.Taylor11
public import YMFlow.Lib.Taylor.Taylor17
public import YMFlow.Lib.Taylor.Taylor19
public import YMFlow.Lib.Taylor.Taylor21
public import YMFlow.Lib.Taylor.Taylor22
public import YMFlow.Lib.Taylor.Taylor23
public import YMFlow.Lib.Taylor.Taylor25
public import YMFlow.Lib.Taylor.Taylor27
public import YMFlow.Lib.Taylor.Taylor33
public import YMFlow.Lib.Torus.Torus07
public import YMFlow.Lib.Ward.Ward02
public import YMFlow.Lib.Ward.Ward03
public import YMFlow.Lib.Ward.Ward06

/-!
# YMFlow.Lib.Ward.Ward07

Library subject `Ward`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M3.Proofs.Ward.StatN`
- `YMFlow.M3.Proofs.Ward.GV`
- `YMFlow.M3.Proofs.Ward.TrT`
- `YMFlow.M3.Proofs.Ward.Words`
- `YMFlow.M3.Proofs.Ward.GD`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Ward

open scoped Topology
open Filter
open YMFlow
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem cd_S1 (W : LocalTerms N c Cj) (X : Lie N) (φ₀ : GLab N) (i j : FLab N) (n : ℕ) :
    ContDiffAt ℝ n (S1 W X φ₀ i j) 0 := by
  unfold S1
  exact ContDiffAt.sum fun e _ => ContDiffAt.sum fun γ _ => (cd_phi3F W X i j _ n).mul (contDiffAt_dF X _ _ _ n)

theorem cd_S2 (W : LocalTerms N c Cj) (X : Lie N) (φ₀ : GLab N) (i j : FLab N) (n : ℕ) :
    ContDiffAt ℝ n (S2 W X φ₀ i j) 0 := by
  unfold S2
  exact ContDiffAt.sum fun e _ => ContDiffAt.sum fun γ _ => (contDiffAt_dF X _ _ _ n).mul (cd_kF W X _ j n)

theorem cd_S3 (W : LocalTerms N c Cj) (X : Lie N) (φ₀ : GLab N) (i j : FLab N) (n : ℕ) :
    ContDiffAt ℝ n (S3 W X φ₀ i j) 0 := by
  unfold S3
  exact ContDiffAt.sum fun e _ => ContDiffAt.sum fun γ _ => (cd_kF W X i _ n).mul (contDiffAt_dF X _ _ _ n)

/-- `[tⁿ]` of a finite sum over the links at `x` of products. -/
theorem tsum_coefProd_eq (x : Pt ℤ) (f g : FLab N → ℝ → ℝ) (hf : ∀ k, ContDiffAt ℝ 2 (f k) 0)
    (hg : ∀ k, ContDiffAt ℝ 2 (g k) 0) (hoff : ∀ k : FLab N, k.1 ∉ YMFlow.Lib.Misc.sL x → (g k = fun _ => 0) ∨ f k = fun _ => 0)
    (n : Fin 3) :
    ∑' k : FLab N, coefProd ![fun m : Fin 3 => taylorCoeff m (f k), fun m : Fin 3 => taylorCoeff m (g k)] n =
      taylorCoeff n (fun t => ∑ e ∈ YMFlow.Lib.Misc.sL x, ∑ γ : LieIdx N, f (e, γ) t * g (e, γ) t) := by
  have hn : (n : ℕ) ≤ 2 := by omega
  simp_rw [← YMFlow.Lib.Taylor.taylorCoeff_mul_coefProd (hf _) (hg _)]
  rw [YMFlow.Lib.Taylor.tsum_FLab_eq x _ fun k hk => ?_]
  · rw [YMFlow.Lib.Taylor.taylorCoeff_sum_Output _ _ _ fun e _ => ContDiffAt.sum fun γ _ =>
      ((hf _).mul (hg _)).of_le (by exact_mod_cast hn)]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [(YMFlow.Lib.Taylor.taylorCoeff_sum_Output _ _ _ fun γ _ => ((hf _).mul (hg _)).of_le (by exact_mod_cast hn))]
  · rcases hoff k hk with h | h
    · simp only [h, mul_zero]; exact YMFlow.Lib.Taylor.taylorCoeff_zero_fun n
    · simp only [h, zero_mul]; exact YMFlow.Lib.Taylor.taylorCoeff_zero_fun n

theorem phiVert_fun (W : LocalTerms N c Cj) (X : Lie N) (i j k : FLab N) :
    phiVert W X ![i, j, k] = fun m : Fin 3 => taylorCoeff m (YMFlow.Lib.Taylor.phi3F W X i j k) :=
  funext fun m => YMFlow.Lib.Taylor.phiVert_eq W X i j k m

theorem Kker_fun (W : LocalTerms N c Cj) (X : Lie N) (i j : FLab N) :
    (Kker W X).entFF i j = fun m : Fin 3 => taylorCoeff m (YMFlow.Lib.Taylor.kF W X i j) :=
  funext fun m => YMFlow.Lib.Taylor.Kker_eq_Ward W X i j m

theorem Dker_fun {l : ℕ} (X : Lie N) (is : Fin l → FLab N) (k : FLab N) (φ : GLab N) :
    (Dker X is).entFG k φ = fun m : Fin 3 => taylorCoeff m (YMFlow.Lib.Taylor.dF X (List.ofFn fun m => YMFlow.Lib.Taylor.dirOf (is m)) k φ) :=
  funext fun m => YMFlow.Lib.Taylor.Dker_eq X is k φ m

/-- **The stationary gauge identity at every order** for a local action stationary at `U^{(t)}`, `|t| ≤ t₀`. -/
theorem stationaryGauge_all (W : LocalTerms N c Cj) (X : Lie N) {t₀ : ℝ} (ht₀ : 0 < t₀)
    (hst : ∀ t, |t| ≤ t₀ → ∀ (e : Link ℤ) (Y : Lie N),
      HasDerivAt (fun s : ℝ => W.diff (magField X t) (expMul (s • atLink e Y) (magField X t))) 0 0)
    (n : Fin 3) : M3.StationaryGauge W X n := by
  intro φ₀ i j
  have hn : (n : ℕ) ≤ 2 := by omega
  have hoff : ∀ (l : List (Link ℤ × Lie N)) (k : FLab N), k.1 ∉ YMFlow.Lib.Misc.sL φ₀.1 → YMFlow.Lib.Taylor.dF X l k φ₀ = fun _ => 0 :=
    fun l k hk => funext (YMFlow.Lib.Taylor.dF_off X l hk)
  have e1 := tsum_coefProd_eq φ₀.1 (fun k => YMFlow.Lib.Taylor.phi3F W X i j k) (fun k => YMFlow.Lib.Taylor.dF X [] k φ₀) (fun k => cd_phi3F W X i j k 2)
    (fun k => contDiffAt_dF X _ _ _ 2) (fun k hk => Or.inl (hoff _ k hk)) n
  have e2 := tsum_coefProd_eq φ₀.1 (fun k => YMFlow.Lib.Taylor.dF X [YMFlow.Lib.Taylor.dirOf i] k φ₀) (fun k => YMFlow.Lib.Taylor.kF W X k j)
    (fun k => contDiffAt_dF X _ _ _ 2) (fun k => cd_kF W X k j 2) (fun k hk => Or.inr (hoff _ k hk)) n
  have e3 := tsum_coefProd_eq φ₀.1 (fun k => YMFlow.Lib.Taylor.kF W X i k) (fun k => YMFlow.Lib.Taylor.dF X [YMFlow.Lib.Taylor.dirOf j] k φ₀)
    (fun k => cd_kF W X i k 2) (fun k => contDiffAt_dF X _ _ _ 2) (fun k hk => Or.inl (hoff _ k hk)) n
  have hl0 : (List.ofFn fun m : Fin 0 => YMFlow.Lib.Taylor.dirOf ((![] : Fin 0 → FLab N) m)) = [] := rfl
  have hl1 : ∀ i' : FLab N, (List.ofFn fun m : Fin 1 => YMFlow.Lib.Taylor.dirOf (![i'] m)) = [YMFlow.Lib.Taylor.dirOf i'] := fun _ => rfl
  simp only [phiVert_fun, Kker_fun, Dker_fun, Dker0, hl0, hl1]
  rw [e1, e2, e3]
  have hev : (fun t => S1 W X φ₀ i j t + S2 W X φ₀ i j t + S3 W X φ₀ i j t) =ᶠ[𝓝 0] fun _ => 0 := by
    have : ∀ᶠ t in 𝓝 (0 : ℝ), |t| ≤ t₀ := by
      have := Metric.closedBall_mem_nhds (0 : ℝ) ht₀
      filter_upwards [this] with t ht
      simpa [Real.dist_eq] using ht
    filter_upwards [this] with t ht
    exact stat_sum W X t (hst t ht) φ₀ i j
  have h0 := YMFlow.Lib.Misc.taylorCoeff_congr hev n
  rw [YMFlow.Lib.Taylor.taylorCoeff_zero_fun, YMFlow.Lib.Torus.taylorCoeff_fun_add ((cd_S1 W X φ₀ i j n).add (cd_S2 W X φ₀ i j n)) (cd_S3 W X φ₀ i j n),
    YMFlow.Lib.Torus.taylorCoeff_fun_add (cd_S1 W X φ₀ i j n) (cd_S2 W X φ₀ i j n)] at h0
  have q1 : taylorCoeff n (S1 W X φ₀ i j) =
      taylorCoeff n (fun t => ∑ e ∈ YMFlow.Lib.Misc.sL φ₀.1, ∑ γ : LieIdx N, YMFlow.Lib.Taylor.phi3F W X i j (e, γ) t * YMFlow.Lib.Taylor.dF X [] (e, γ) φ₀ t) :=
    rfl
  have q2 : taylorCoeff n (S2 W X φ₀ i j) = taylorCoeff n (fun t => ∑ e ∈ YMFlow.Lib.Misc.sL φ₀.1, ∑ γ : LieIdx N,
      YMFlow.Lib.Taylor.dF X [YMFlow.Lib.Taylor.dirOf i] (e, γ) φ₀ t * YMFlow.Lib.Taylor.kF W X (e, γ) j t) := rfl
  have q3 : taylorCoeff n (S3 W X φ₀ i j) = taylorCoeff n (fun t => ∑ e ∈ YMFlow.Lib.Misc.sL φ₀.1, ∑ γ : LieIdx N,
      YMFlow.Lib.Taylor.kF W X i (e, γ) t * YMFlow.Lib.Taylor.dF X [YMFlow.Lib.Taylor.dirOf j] (e, γ) φ₀ t) := rfl
  rw [← q1, ← q2, ← q3]
  linarith

end YMFlow.Lib.Ward

namespace YMFlow.Lib.Ward

open scoped Matrix.Norms.Frobenius Topology ContDiff
open Filter
open YMFlow
variable {N : ℕ}

/-- The structure constants: the component `c` of `[u_φ,u_ψ]`, `0` at different points. -/
def sC (φ : GLab N) (c : LieIdx N) (ψ : GLab N) : ℝ :=
  if φ.1 = ψ.1 then inner ℝ (lieBasis N c) (YMFlow.Lib.SUChart.br (lieBasis N φ.2) (lieBasis N ψ.2)) else 0

theorem sC_trace (φ : GLab N) (c : LieIdx N) : sC φ c (φ.1, c) = 0 := by
  unfold sC
  rw [if_pos rfl]
  have h := YMFlow.Lib.SUChart.inner_br (lieBasis N φ.2) (lieBasis N c) (lieBasis N c)
  rw [real_inner_comm] at h ⊢
  linarith [real_inner_comm (lieBasis N c) (YMFlow.Lib.SUChart.br (lieBasis N φ.2) (lieBasis N c))]

/-- The gauge vector fields and the Haar densities of a space of fields, at the parameter `t`. -/
structure GaugeV {Ix : Type} (supp : Pt ℤ → Finset Ix) (v : Ix → GLab N → ℝ → Lie N → Lie N)
    (h : Ix → ℝ → Lie N → ℝ) : Prop where
  off : ∀ k φ t, k ∉ supp φ.1 → v k φ t = fun _ => 0
  sm : ∀ k φ t (n : ℕ), ContDiffAt ℝ n (v k φ t) 0
  comm : ∀ k φ ψ t, ∀ᶠ Y in 𝓝 (0 : Lie N), fderiv ℝ (v k ψ t) Y (v k φ t Y) - fderiv ℝ (v k φ t) Y (v k ψ t Y) =
    ∑ c, sC φ c ψ • v k (φ.1, c) t Y
  hsm : ∀ k t (n : ℕ), ContDiffAt ℝ n (h k t) 0
  hD : ∀ k t, fderiv ℝ (h k t) 0 = 0
  hdiv : ∀ k φ t, ∀ᶠ Y in 𝓝 (0 : Lie N), fderiv ℝ (h k t) Y (v k φ t Y) =
    ∑ β, inner ℝ (lieBasis N β) (fderiv ℝ (v k φ t) Y (lieBasis N β))

/-- The two generators at the ends of the link `k` of the gauge parameter `1_xZ`. -/
def gZ (X : Lie N) (t : ℝ) (k : Link ℤ) (x : Pt ℤ) (Z : Lie N) : Lie N × Lie N :=
  ((Pi.single x Z : Pt ℤ → Lie N) k.1, adSU (magField X t k) ((Pi.single x Z : Pt ℤ → Lie N) k.tgt))

theorem MY_eq_cZ (X : Lie N) (t : ℝ) (x : Pt ℤ) (Z : Lie N) (k : Link ℤ) (s : ℝ) (Y : Lie N) :
    YMFlow.Lib.Taylor.MY X t x Z k (s, Y) = ((YMFlow.Lib.Taylor.cZ (gZ X t k x Z) Y s : SU N) : YMFlow.Lib.SUChart.Mat N) := by
  set W := (Pi.single x Z : Pt ℤ → Lie N) k.tgt with hW
  have e : magField X t k * expSU (s • W) = expSU (s • adSU (magField X t k) W) * magField X t k := by
    rw [YMFlow.Lib.SUChart.mul_expSU, YMFlow.Lib.SUChart.adSU_smul]
  have e2 := congrArg (fun V : SU N => (V : YMFlow.Lib.SUChart.Mat N)) e
  simp only [Submonoid.coe_mul, YMFlow.Lib.SUChart.expSU_smul_mat] at e2
  have u := YMFlow.Lib.SUChart.self_mul_star_SU (magField X t k)
  unfold YMFlow.Lib.Taylor.MY
  rw [YMFlow.Lib.Taylor.cZ_val]
  show NormedSpace.exp (s • -((Pi.single x Z : Pt ℤ → Lie N) k.1).mat) * (YMFlow.Lib.Taylor.EL Y * ((magField X t k : SU N) : YMFlow.Lib.SUChart.Mat N)) *
    NormedSpace.exp (s • W.mat) * star ((magField X t k : SU N) : YMFlow.Lib.SUChart.Mat N) = _
  rw [mul_assoc, mul_assoc, mul_assoc (YMFlow.Lib.Taylor.EL Y), ← mul_assoc ((magField X t k : SU N) : YMFlow.Lib.SUChart.Mat N), e2, mul_assoc _ _ (star _), u,
    mul_one, ← mul_assoc]
  rfl

/-- `𝒟(A)φ` at the link `k` as a function of `A_k`. -/
def vL (X : Lie N) (k : Link ℤ) (φ : GLab N) (t : ℝ) (Y : Lie N) : Lie N :=
  YMFlow.Lib.SUChart.matActLin (Upsilon X t (midpt k) (ptR k.1)) (YMFlow.Lib.Taylor.ww (gZ X t k φ.1 (lieBasis N φ.2))
    (YMFlow.Lib.SUChart.matActLin (Upsilon X t (ptR k.1) (midpt k)) Y))

/-- `-log` of the Haar density at the link `k`. -/
def hL (H : HaarChart N) (X : Lie N) (k : Link ℤ) (t : ℝ) (Y : Lie N) : ℝ :=
  logUpsilonNeg H (YMFlow.Lib.SUChart.matActLin (Upsilon X t (ptR k.1) (midpt k)) Y)

theorem tendsto_matActL (M : LieEnd N) : Tendsto (YMFlow.Lib.SUChart.matActLin M) (𝓝 0) (𝓝 (0 : Lie N)) := by
  have := (YMFlow.Lib.SUChart.matActLin M).continuous.tendsto 0; rwa [map_zero] at this

/-- `𝒟(A)φ` at `k` is `vL` of `A_k` for small `A_k`. -/
theorem eventually_transDA (X : Lie N) (t : ℝ) (k : Link ℤ) (φ : GLab N) : ∀ᶠ Y in 𝓝 (0 : Lie N),
    ∀ A : Field ℤ (Lie N), A k = Y → transDA X t A (Pi.single φ.1 (lieBasis N φ.2)) k = vL X k φ t Y := by
  filter_upwards [(tendsto_matActL (Upsilon X t (ptR k.1) (midpt k))).eventually YMFlow.Lib.Taylor.eventually_good] with Y hY A hA
  rw [YMFlow.Lib.Taylor.transDA_eq_FY]
  unfold vL YMFlow.Lib.Taylor.trA
  rw [hA, YMFlow.Lib.SUChart.matActL_apply]
  congr 1
  have h := (hY.hasDerivAt_log (gZ X t k φ.1 (lieBasis N φ.2))).deriv
  rw [← h]
  refine congrArg (fun f => deriv f 0) (funext fun s => ?_)
  unfold YMFlow.Lib.Taylor.FY
  rw [MY_eq_cZ]
  rfl

theorem gZ_off (X : Lie N) (t : ℝ) {k : Link ℤ} {x : Pt ℤ} (Z : Lie N) (h : k ∉ YMFlow.Lib.Misc.sL x) : gZ X t k x Z = 0 := by
  rw [YMFlow.Lib.Misc.mem_Sx_iff, not_or] at h
  unfold gZ
  rw [Pi.single_eq_of_ne h.1, Pi.single_eq_of_ne h.2, YMFlow.Lib.SUChart.adSU_zero]
  rfl

theorem br_zero_left (Z : Lie N) : YMFlow.Lib.SUChart.br 0 Z = 0 := by
  unfold YMFlow.Lib.SUChart.br; simp [YMFlow.Lib.SUChart.mat_zero]

theorem br_zero_right (Z : Lie N) : YMFlow.Lib.SUChart.br Z 0 = 0 := by
  unfold YMFlow.Lib.SUChart.br; simp [YMFlow.Lib.SUChart.mat_zero]

theorem br_ad (g : SU N) (Y Z : Lie N) : YMFlow.Lib.SUChart.br (adSU g Y) (adSU g Z) = adSU g (YMFlow.Lib.SUChart.br Y Z) := by
  refine YMFlow.Lib.SUChart.lie_ext ?_
  rw [YMFlow.Lib.SUChart.br_mat, YMFlow.Lib.SUChart.adSU_mat, YMFlow.Lib.SUChart.adSU_mat, YMFlow.Lib.SUChart.adSU_mat, YMFlow.Lib.SUChart.br_mat]
  have u := YMFlow.Lib.SUChart.star_mul_self' g
  have k : ∀ P Q : YMFlow.Lib.SUChart.Mat N, (g : YMFlow.Lib.SUChart.Mat N) * P * star (g : YMFlow.Lib.SUChart.Mat N) * ((g : YMFlow.Lib.SUChart.Mat N) * Q * star (g : YMFlow.Lib.SUChart.Mat N)) =
      (g : YMFlow.Lib.SUChart.Mat N) * (P * Q) * star (g : YMFlow.Lib.SUChart.Mat N) := fun P Q => by
    calc _ = (g : YMFlow.Lib.SUChart.Mat N) * P * (star (g : YMFlow.Lib.SUChart.Mat N) * (g : YMFlow.Lib.SUChart.Mat N)) * Q * star (g : YMFlow.Lib.SUChart.Mat N) := by noncomm_ring
      _ = _ := by rw [u]; noncomm_ring
  rw [k, k]; noncomm_ring

/-- The bracket of two gauge parameters. -/
theorem gZ_br (X : Lie N) (t : ℝ) (k : Link ℤ) (φ ψ : GLab N) :
    (YMFlow.Lib.SUChart.br (gZ X t k φ.1 (lieBasis N φ.2)).1 (gZ X t k ψ.1 (lieBasis N ψ.2)).1,
      YMFlow.Lib.SUChart.br (gZ X t k φ.1 (lieBasis N φ.2)).2 (gZ X t k ψ.1 (lieBasis N ψ.2)).2) =
      ∑ c, sC φ c ψ • gZ X t k φ.1 (lieBasis N c) := by
  have e : ∑ c, sC φ c ψ • gZ X t k φ.1 (lieBasis N c) =
      gZ X t k φ.1 (if φ.1 = ψ.1 then YMFlow.Lib.SUChart.br (lieBasis N φ.2) (lieBasis N ψ.2) else 0) := by
    have s : (if φ.1 = ψ.1 then YMFlow.Lib.SUChart.br (lieBasis N φ.2) (lieBasis N ψ.2) else 0) = ∑ c, sC φ c ψ • lieBasis N c := by
      unfold sC
      split_ifs
      · exact YMFlow.Lib.SUChart.lie_eq_sum _
      · simp
    rw [s]
    unfold gZ
    simp only [Pi.single_apply]
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_sum, Prod.smul_fst]
      split_ifs <;> simp
    · simp only [Prod.snd_sum, Prod.smul_snd]
      split_ifs
      · show _ = YMFlow.Lib.SUChart.adLin _ _
        rw [map_sum]
        exact Finset.sum_congr rfl fun c _ => by rw [map_smul]; rfl
      · simp [YMFlow.Lib.SUChart.adSU_zero]
  rw [e]
  unfold gZ
  rw [br_ad]
  simp only [Pi.single_apply]
  by_cases h : φ.1 = ψ.1
  · rw [if_pos h, h]
    refine Prod.ext ?_ ?_
    · dsimp only; split_ifs <;> simp [br_zero_left]
    · dsimp only; split_ifs <;> simp [br_zero_left]
  · rw [if_neg h]
    refine Prod.ext ?_ ?_
    · dsimp only
      split_ifs with h1 h2 <;> first | exact absurd (h1.symm.trans h2) h | simp [br_zero_left, br_zero_right]
    · dsimp only
      split_ifs with h1 h2 <;> first | exact absurd (h1.symm.trans h2) h | simp [br_zero_left, br_zero_right]

theorem fderiv_vL (X : Lie N) (k : Link ℤ) (φ : GLab N) (t : ℝ) {Y : Lie N}
    (h : DifferentiableAt ℝ (YMFlow.Lib.Taylor.ww (gZ X t k φ.1 (lieBasis N φ.2))) (YMFlow.Lib.SUChart.matActLin (Upsilon X t (ptR k.1) (midpt k)) Y)) (V : Lie N) :
    fderiv ℝ (vL X k φ t) Y V = YMFlow.Lib.SUChart.matActLin (Upsilon X t (midpt k) (ptR k.1)) (fderiv ℝ (YMFlow.Lib.Taylor.ww (gZ X t k φ.1 (lieBasis N φ.2)))
      (YMFlow.Lib.SUChart.matActLin (Upsilon X t (ptR k.1) (midpt k)) Y) (YMFlow.Lib.SUChart.matActLin (Upsilon X t (ptR k.1) (midpt k)) V)) := by
  have d := (YMFlow.Lib.SUChart.matActLin (Upsilon X t (midpt k) (ptR k.1))).hasFDerivAt.comp Y
    (h.hasFDerivAt.comp Y (YMFlow.Lib.SUChart.matActLin (Upsilon X t (ptR k.1) (midpt k))).hasFDerivAt)
  exact congrArg (fun L => L V) (HasFDerivAt.fderiv (f := vL X k φ t) d)

/-- **The gauge vector fields of one lattice.** -/
theorem gaugeV_one (H : HaarChart N) (X : Lie N) : GaugeV (YMFlow.Lib.Misc.sL) (vL X) (hL H X) := by
  have T : ∀ k t, Tendsto (YMFlow.Lib.SUChart.matActLin (Upsilon X t (ptR k.1) (midpt k))) (𝓝 0) (𝓝 (0 : Lie N)) := fun k t => tendsto_matActL _
  have cP : ∀ k t (n : WithTop ℕ∞), ContDiff ℝ n (YMFlow.Lib.SUChart.matActLin (Upsilon X t (ptR k.1) (midpt k)) : Lie N → Lie N) :=
    fun k t n => (YMFlow.Lib.SUChart.matActLin _).contDiff
  have hsm : ∀ k t (n : ℕ), ContDiffAt ℝ n (hL H X k t) 0 := fun k t n => by
    refine ContDiffAt.comp (0 : Lie N) ?_ (cP k t n).contDiffAt
    rw [map_zero]; exact contDiffAt_logUps H n
  refine ⟨fun k φ t hk => ?_, fun k φ t n => ?_, fun k φ ψ t => ?_, hsm, fun k t => ?_, fun k φ t => ?_⟩
  · funext Y
    unfold vL
    rw [gZ_off X t _ hk, YMFlow.Lib.Taylor.ww_zero, map_zero]
  · have h1 : ContDiffAt ℝ n (YMFlow.Lib.Taylor.ww (gZ X t k φ.1 (lieBasis N φ.2))) (YMFlow.Lib.SUChart.matActLin (Upsilon X t (ptR k.1) (midpt k)) 0) := by
      rw [map_zero]; exact YMFlow.Lib.Taylor.contDiffAt_ww _ n
    have h2 := h1.comp (0 : Lie N) (cP k t n).contDiffAt
    exact (YMFlow.Lib.SUChart.matActLin (Upsilon X t (midpt k) (ptR k.1))).contDiff.contDiffAt.comp _ h2
  · filter_upwards [(T k t).eventually (YMFlow.Lib.Taylor.eventually_good2 (gZ X t k φ.1 (lieBasis N φ.2)) (gZ X t k ψ.1 (lieBasis N ψ.2)))]
      with Y hY
    rw [fderiv_vL X k ψ t hY.2.2, fderiv_vL X k φ t hY.2.1]
    unfold vL
    rw [YMFlow.Lib.SUChart.PQ, YMFlow.Lib.SUChart.PQ, ← map_sub, YMFlow.Lib.Taylor.ww_comm hY.1 _ _ hY.2.1 hY.2.2, gZ_br, YMFlow.Lib.OneStep.ww_sum, map_sum]
    exact Finset.sum_congr rfl fun c _ => map_smul _ _ _
  · refine fderiv_eq_zero_of_even ?_
    filter_upwards [(T k t).eventually (Metric.ball_mem_nhds (0 : Lie N) H.r_pos)] with Y hY
    unfold hL
    rw [map_neg, logUpsilonNeg_neg H hY]
  · filter_upwards [(T k t).eventually (YMFlow.Lib.Taylor.eventually_good2 (gZ X t k φ.1 (lieBasis N φ.2)) (gZ X t k φ.1 (lieBasis N φ.2))),
      (T k t).eventually (haar_log H (gZ X t k φ.1 (lieBasis N φ.2))),
      (T k t).eventually ((contDiffAt_logUps H 1).eventually (by simp))] with Y h1 h2 h3
    have d : HasFDerivAt (hL H X k t) ((fderiv ℝ (logUpsilonNeg H) (YMFlow.Lib.SUChart.matActLin (Upsilon X t (ptR k.1) (midpt k)) Y)).comp
        (YMFlow.Lib.SUChart.matActLin (Upsilon X t (ptR k.1) (midpt k)))) Y :=
      (h3.differentiableAt one_ne_zero).hasFDerivAt.comp Y (YMFlow.Lib.SUChart.matActLin _).hasFDerivAt
    rw [d.fderiv]
    simp only [ContinuousLinearMap.comp_apply, fderiv_vL X k φ t h1.2.1]
    rw [YMFlow.Lib.SUChart.trace_PQ, ← h2]
    unfold vL
    rw [YMFlow.Lib.SUChart.PQ]

end YMFlow.Lib.Ward

namespace YMFlow.Lib.Ward

open scoped Matrix.Norms.Frobenius
open YMFlow
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

/-- The coefficients of `t⁰, t¹, t²` of a function as an element of `T3`. -/
def tT (f : ℝ → ℝ) : T3 := T3.mk (YMFlow.Lib.Taylor.tay f)

end YMFlow.Lib.Ward

namespace YMFlow.Lib.Ward.T3

open scoped Matrix.Norms.Frobenius
open YMFlow
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem finset_sum_apply {ι : Type*} (s : Finset ι) (a : ι → T3) (n : Fin 3) :
    (∑ i ∈ s, a i) n = ∑ i ∈ s, a i n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, T3.add_apply, ih]

end YMFlow.Lib.Ward.T3

namespace YMFlow.Lib.Ward

open scoped Matrix.Norms.Frobenius
open YMFlow
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem tT_apply (f : ℝ → ℝ) (n : Fin 3) : tT f n = taylorCoeff n f := rfl

theorem tT_mul {f g : ℝ → ℝ} (hf : ContDiffAt ℝ 2 f 0) (hg : ContDiffAt ℝ 2 g 0) :
    tT (fun t => f t * g t) = tT f * tT g := by
  refine T3.ext fun n => ?_
  rw [tT, T3.mk_apply, YMFlow.Lib.Taylor.tay_mul hf hg]
  show coefProd ![YMFlow.Lib.Taylor.tay f, YMFlow.Lib.Taylor.tay g] n = _
  rw [T3.coefProd_two]
  rfl

theorem tT_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (hf : ∀ i, ContDiffAt ℝ 2 (f i) 0) :
    tT (fun t => ∑ i ∈ s, f i t) = ∑ i ∈ s, tT (f i) := by
  refine T3.ext fun n => ?_
  rw [tT, T3.mk_apply, YMFlow.Lib.Taylor.tay_sum s f hf, T3.finset_sum_apply]
  rfl

theorem tT_const (a : ℝ) : tT (fun _ => a) = a • (1 : T3) := by
  refine T3.ext3 ?_ ?_ ?_ <;> simp [tT, YMFlow.Lib.Taylor.tay, YMFlow.Lib.Misc.tc_const]

theorem tT_pow_mul (m : ℕ) (a : ℝ) (n : Fin 3) :
    tT (fun t => t ^ m * a) n = if (n : ℕ) = m then a else 0 := by
  rw [tT_apply, show (fun t : ℝ => t ^ m * a) = fun t => a * t ^ m from funext fun t => mul_comm _ _,
    YMFlow.Lib.Taylor.taylorCoeff_const_mul]
  unfold taylorCoeff
  rw [iteratedDeriv_fun_pow_zero]
  split_ifs with h
  · subst h; field_simp
  · simp

theorem phT_eq_ex (X : Lie N) (t : ℝ) (u : Pt ℤ) (y : Dir → ℝ) :
    YMFlow.Lib.Taylor.phT X t u y = YMFlow.Lib.SUChart.ex (adMat X) (((u 0 : ℝ) * y 1) * t) := by
  unfold YMFlow.Lib.Taylor.phT YMFlow.Lib.SUChart.Ex YMFlow.Lib.SUChart.ex
  rw [mul_comm t]

theorem contDiff_phT (X : Lie N) (u : Pt ℤ) (y : Dir → ℝ) (a b : LieIdx N) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun t => YMFlow.Lib.Taylor.phT X t u y a b) := by
  simp only [phT_eq_ex]
  exact YMFlow.Lib.Taylor.contDiff_ex_entry _ _ a b

/-- The phase as a matrix over `T3`. -/
def eM (X : Lie N) (u : Pt ℤ) (y : Dir → ℝ) : Matrix (LieIdx N) (LieIdx N) T3 :=
  Matrix.of fun a b => tT fun t => YMFlow.Lib.Taylor.phT X t u y a b

theorem phT_mul_transpose (X : Lie N) (t : ℝ) (u : Pt ℤ) (y : Dir → ℝ) :
    YMFlow.Lib.Taylor.phT X t u y * (YMFlow.Lib.Taylor.phT X t u y).transpose = 1 := by
  unfold YMFlow.Lib.Taylor.phT
  rw [YMFlow.Lib.SUChart.Ex_transpose, YMFlow.Lib.SUChart.Ex_mul_neg]

theorem phT_transpose_mul (X : Lie N) (t : ℝ) (u : Pt ℤ) (y : Dir → ℝ) :
    (YMFlow.Lib.Taylor.phT X t u y).transpose * YMFlow.Lib.Taylor.phT X t u y = 1 := by
  unfold YMFlow.Lib.Taylor.phT
  rw [YMFlow.Lib.SUChart.Ex_transpose, YMFlow.Lib.SUChart.Ex_neg_mul]

theorem one_T3 {ι : Type*} [DecidableEq ι] (a b : ι) :
    tT (fun _ => (1 : Matrix ι ι ℝ) a b) = (1 : Matrix ι ι T3) a b := by
  rw [tT_const, Matrix.one_apply, Matrix.one_apply]
  split_ifs <;> simp

theorem eM_mul_transpose (X : Lie N) (u : Pt ℤ) (y : Dir → ℝ) : eM X u y * (eM X u y).transpose = 1 := by
  ext a b
  rw [Matrix.mul_apply, ← one_T3, ← phT_mul_transpose X 0 u y]
  have h : (fun t : ℝ => ((YMFlow.Lib.Taylor.phT X t u y * (YMFlow.Lib.Taylor.phT X t u y).transpose) a b)) = fun _ =>
      (YMFlow.Lib.Taylor.phT X 0 u y * (YMFlow.Lib.Taylor.phT X 0 u y).transpose) a b := by
    funext t; rw [phT_mul_transpose, phT_mul_transpose]
  rw [← h]
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  rw [tT_sum _ _ fun β => ((contDiff_phT X u y a β).mul (contDiff_phT X u y b β)).contDiffAt]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [tT_mul (contDiff_phT X u y a β).contDiffAt (contDiff_phT X u y b β).contDiffAt]
  rfl

theorem eM_transpose_mul (X : Lie N) (u : Pt ℤ) (y : Dir → ℝ) : (eM X u y).transpose * eM X u y = 1 := by
  ext a b
  rw [Matrix.mul_apply, ← one_T3, ← phT_transpose_mul X 0 u y]
  have h : (fun t : ℝ => (((YMFlow.Lib.Taylor.phT X t u y).transpose * YMFlow.Lib.Taylor.phT X t u y) a b)) = fun _ =>
      ((YMFlow.Lib.Taylor.phT X 0 u y).transpose * YMFlow.Lib.Taylor.phT X 0 u y) a b := by
    funext t; rw [phT_transpose_mul, phT_transpose_mul]
  rw [← h]
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  rw [tT_sum _ _ fun β => ((contDiff_phT X u y β a).mul (contDiff_phT X u y β b)).contDiffAt]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [tT_mul (contDiff_phT X u y β a).contDiffAt (contDiff_phT X u y β b).contDiffAt]
  rfl

theorem eM_zero (X : Lie N) (u : Pt ℤ) (y : Dir → ℝ) (a b : LieIdx N) :
    eM X u y a b 0 = if a = b then 1 else 0 := by
  simp only [eM, Matrix.of_apply, tT_apply, Fin.val_zero, YMFlow.Lib.Taylor.taylorCoeff_zero_eq, YMFlow.Lib.Taylor.phT]
  rw [zero_mul, YMFlow.Lib.SUChart.Ex_zero, Matrix.one_apply]

theorem eval_apply {S S' : Type} (G : TKer N S S') (t : ℝ) (s : S) (s' : S') (b c : LieIdx N) :
    G.eval t s s' b c = ∑ m : Fin 3, t ^ (m : ℕ) * G m s s' b c := by
  unfold TKer.eval
  rw [Matrix.sum_apply]
  simp only [Matrix.smul_apply, smul_eq_mul]

theorem contDiff_eval {S S' : Type} (G : TKer N S S') (s : S) (s' : S') (b c : LieIdx N) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun t => G.eval t s s' b c) := by
  simp only [eval_apply]
  fun_prop

theorem tT_eval {S S' : Type} (G : TKer N S S') (s : S) (s' : S') (b c : LieIdx N) :
    tT (fun t => G.eval t s s' b c) = T3.mk fun n => G n s s' b c := by
  simp only [eval_apply]
  rw [tT_sum _ _ fun m => by fun_prop]
  refine T3.ext fun n => ?_
  rw [T3.finset_sum_apply, T3.mk_apply]
  simp only [tT_pow_mul]
  rw [Finset.sum_eq_single n]
  · simp
  · intro m _ hm
    rw [if_neg]
    intro h
    exact hm (Fin.ext h.symm)
  · simp

theorem magPhase_eq (X : Lie N) (t : ℝ) (u : Pt ℤ) (y : Dir → ℝ) :
    magPhase X t ((u 0 : ℝ) * y 1) = YMFlow.Lib.Taylor.phT X t u y := rfl

theorem magPhase_neg_eq (X : Lie N) (t : ℝ) (u : Pt ℤ) (y : Dir → ℝ) :
    magPhase X t (-((u 0 : ℝ) * y 1)) = (YMFlow.Lib.Taylor.phT X t u y).transpose := by
  unfold YMFlow.Lib.Taylor.phT
  rw [YMFlow.Lib.SUChart.Ex_transpose]
  show NormedSpace.exp ((t * -((u 0 : ℝ) * y 1)) • adMat X) = NormedSpace.exp ((-(t * ((u 0 : ℝ) * y 1))) • adMat X)
  rw [mul_neg]

theorem contDiff_transDerivW (W : LocalTerms N c Cj) (X : Lie N) {m : ℕ} (es : Fin (m + 1) → Link ℤ)
    (Ys : Fin (m + 1) → Lie N) (n : ℕ) : ContDiff ℝ n (fun t => transDerivW W X t es Ys) := by
  have h : (fun t => transDerivW W X t es Ys) =
      fun t => ∑' p, YMFlow.Lib.Taylor.dD (YMFlow.Lib.Taylor.tTerm W X t p) 0 ((es 0, Ys 0) :: List.ofFn fun i => (es i.succ, Ys i.succ)) := by
    funext t
    rw [← List.ofFn_succ (f := fun i => (es i, Ys i))]
    unfold transDerivW
    refine tsum_congr fun p => ?_
    rw [YMFlow.Lib.Taylor.dD_ofFn_dirDeriv]
    rfl
  rw [h]
  exact YMFlow.Lib.Taylor.contDiff_tsum_dD W X _ _ n

/-- The third derivatives `Φ'''(i,(g,γ),(f,β))` as a matrix over `T3`. -/
def pM (W : LocalTerms N c Cj) (X : Lie N) (i : FLab N) (g f : Link ℤ) : Matrix (LieIdx N) (LieIdx N) T3 :=
  Matrix.of fun γ β => T3.mk (phiVert W X ![i, (g, γ), (f, β)])

/-- The equivalence `ι³ ≃ (Fin 3 → ι)`. -/
def fin3Equiv (ι : Type) : ι × ι × ι ≃ (Fin 3 → ι) where
  toFun x := ![x.1, x.2.1, x.2.2]
  invFun r := (r 0, r 1, r 2)
  left_inv _ := rfl
  right_inv r := by funext i; fin_cases i <;> rfl

end YMFlow.Lib.Ward

namespace YMFlow.Lib.Ward

variable {α β γ δ : Type} {w : α → ℝ} {z : β → ℝ} {y : γ → ℝ} {x : δ → ℝ}

theorem n3_mul_four (a b c d : T3) : n3 (a * b * c * d) ≤ n3 a * n3 b * n3 c * n3 d :=
  (n3_mul_le _ _).trans (mul_le_mul_of_nonneg_right ((n3_mul_le _ _).trans
    (mul_le_mul_of_nonneg_right (n3_mul_le _ _) (n3_nonneg _))) (n3_nonneg _))

/-- A word of four matrices converges absolutely. -/
theorem sm_four (hw : IsWt w) (hz : IsWt z) (hy : IsWt y) (hx : IsWt x) {P : α → β → T3} {X : β → γ → T3}
    {Q : γ → δ → T3} {Y : δ → α → T3} (hP : GG w z P) (hX : DD z y X) (hQ : GG y x Q) (hY : DD x w Y) :
    Sm fun p : α × β × γ × δ => P p.1 p.2.1 * X p.2.1 p.2.2.1 * Q p.2.2.1 p.2.2.2 * Y p.2.2.2 p.1 := by
  obtain ⟨k, C, hC, h1⟩ := hP
  obtain ⟨l, C', hC', h2⟩ := hQ
  obtain ⟨D, hD, h3⟩ := hX (k + l + 6)
  obtain ⟨D', hD', h4⟩ := hY (k + l + 6)
  refine ((hw.prod (hz.prod (hy.prod hx))).sm_of (C := C * C' * D * D') fun p => ?_).1
  obtain ⟨a, b, c, d⟩ := p
  show n3 (P a b * X b c * Q c d * Y d a) * (w a * (z b * (y c * x d))) ^ 6 ≤ _
  have a1 := hw.pow_pos a
  have a2 := hz.pow_pos b
  have a3 := hy.pow_pos c
  have a4 := hx.pow_pos d
  have nX := n3_nonneg (X b c)
  have nY := n3_nonneg (Y d a)
  have nQ := n3_nonneg (Q c d)
  have nP := n3_nonneg (P a b)
  have e1 : n3 (P a b * X b c * Q c d * Y d a) ≤
      C * (w a ^ k * z b ^ k) * n3 (X b c) * (C' * (y c ^ l * x d ^ l)) * n3 (Y d a) :=
    (n3_mul_four _ _ _ _).trans (mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_right (h1 a b) nX)
      (h2 c d) nQ (mul_nonneg ((nP).trans (h1 a b)) nX)) nY)
  have b1 : z b ^ (k + 6) * y c ^ (l + 6) ≤ z b ^ (k + l + 6) * y c ^ (k + l + 6) :=
    mul_le_mul (hz.pow_le b (by omega)) (hy.pow_le c (by omega)) (a3 _).le (a2 _).le
  have b2 : x d ^ (l + 6) * w a ^ (k + 6) ≤ x d ^ (k + l + 6) * w a ^ (k + l + 6) :=
    mul_le_mul (hx.pow_le d (by omega)) (hw.pow_le a (by omega)) (a1 _).le (a4 _).le
  calc n3 (P a b * X b c * Q c d * Y d a) * (w a * (z b * (y c * x d))) ^ 6
      ≤ C * (w a ^ k * z b ^ k) * n3 (X b c) * (C' * (y c ^ l * x d ^ l)) * n3 (Y d a) *
          (w a * (z b * (y c * x d))) ^ 6 :=
        mul_le_mul_of_nonneg_right e1 (pow_nonneg (mul_nonneg (hw.pos a).le (mul_nonneg (hz.pos b).le
          (mul_nonneg (hy.pos c).le (hx.pos d).le))) 6)
    _ = C * C' * ((n3 (X b c) * (z b ^ (k + 6) * y c ^ (l + 6))) * (n3 (Y d a) * (x d ^ (l + 6) * w a ^ (k + 6)))) := by
        ring
    _ ≤ C * C' * (D * D') := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul ((mul_le_mul_of_nonneg_left b1 nX).trans (h3 b c))
          ((mul_le_mul_of_nonneg_left b2 nY).trans (h4 d a)) ?_ hD) (mul_nonneg hC hC')
        exact mul_nonneg nY (mul_nonneg (a4 _).le (a1 _).le)
    _ = _ := by ring

/-- The value of a word of four matrices. -/
theorem tsum_four (hw : IsWt w) (hz : IsWt z) (hy : IsWt y) (hx : IsWt x) {P : α → β → T3} {X : β → γ → T3}
    {Q : γ → δ → T3} {Y : δ → α → T3} (hP : GG w z P) (hX : DD z y X) (hQ : GG y x Q) (hY : DD x w Y) :
    ∑' p : α × β × γ × δ, P p.1 p.2.1 * X p.2.1 p.2.2.1 * Q p.2.2.1 p.2.2.2 * Y p.2.2.2 p.1 =
      L P (mm X (mm Q Y)) := by
  have s := sm_four hw hz hy hx hP hX hQ hY
  rw [s.tsum_prod]
  refine tsum_congr fun a => ?_
  have s1 := s.fst a
  rw [s1.tsum_prod]
  refine tsum_congr fun b => ?_
  have s2 := s1.fst b
  rw [s2.tsum_prod]
  have s3 : Sm fun c => X b c * mm Q Y c a :=
    sm_vd_vg hy (hX.row hz b) (((hQ.mm_dd hy hx hw hY).gg hw hy).col hw a)
  show _ = P a b * ∑' c, X b c * mm Q Y c a
  rw [← s3.summable.tsum_mul_left]
  refine tsum_congr fun c => ?_
  have s4 : Sm fun d => Q c d * Y d a := sm_vg_vd hx (hQ.row hy c) (hY.col hw a)
  show _ = P a b * (X b c * ∑' d, Q c d * Y d a)
  rw [← mul_assoc, ← s4.summable.tsum_mul_left]
  exact tsum_congr fun d => mul_assoc _ _ _

end YMFlow.Lib.Ward

namespace YMFlow.Lib.Ward.T3

theorem coefProd_three (f g h : Fin 3 → ℝ) (n : Fin 3) : coefProd ![f, g, h] n = (T3.mk f * T3.mk g * T3.mk h) n := by
  rw [T3.coefProd_eq_prod, Fin.prod_univ_three]; rfl

theorem coefProd_four (f g h k : Fin 3 → ℝ) (n : Fin 3) :
    coefProd ![f, g, h, k] n = (T3.mk f * T3.mk g * T3.mk h * T3.mk k) n := by
  rw [T3.coefProd_eq_prod, Fin.prod_univ_four]; rfl

theorem coefProd_five (f g h k l : Fin 3 → ℝ) (n : Fin 3) :
    coefProd ![f, g, h, k, l] n = (T3.mk f * T3.mk g * T3.mk h * T3.mk k * T3.mk l) n := by
  rw [T3.coefProd_eq_prod, Fin.prod_univ_five]; rfl

end YMFlow.Lib.Ward.T3

namespace YMFlow.Lib.Ward

/-- A kernel by its coefficients as a matrix over `T3`. -/
def tl {α β : Type} (F : Fin 3 → α → β → ℝ) : α → β → T3 := fun a b => T3.mk fun m => F m a b

end YMFlow.Lib.Ward

namespace YMFlow.Lib.Ward.Sm

/-- The sum of the coefficients is the coefficient of the sum. -/
theorem coef {ι : Type} {f : ι → T3} (h : Sm f) (n : Fin 3) : ∑' i, f i n = (∑' i, f i) n :=
  (T3.tsum_apply h.summable n).symm

end YMFlow.Lib.Ward.Sm

namespace YMFlow.Lib.Ward.VD

variable {F Gp C CG : Type}

/-- The vertices of a space of fields. -/
def ofS (S : LoopSpace F Gp C CG) (wF : F → ℝ) (wG : Gp → ℝ) (supp : Gp → Finset F) (CC : Gp → Gp → Gp → T3) :
    VD F Gp where
  wF := wF
  wG := wG
  K i j := T3.mk (S.phiV 2 ![i, j])
  D k φ := T3.mk (S.dV 0 ![] k φ)
  S i a b := T3.mk (S.phiV 3 ![i, a, b])
  V4 i j a b := T3.mk (S.phiV 4 ![i, j, a, b])
  D1 i k φ := T3.mk (S.dV 1 ![i] k φ)
  D2 i j k φ := T3.mk (S.dV 2 ![i, j] k φ)
  W1 i := T3.mk (S.wV 1 ![i])
  W2 i j := T3.mk (S.wV 2 ![i, j])
  CC := CC
  supp := supp

end YMFlow.Lib.Ward.VD

namespace YMFlow.Lib.Ward

open scoped Matrix.Norms.Frobenius Topology ContDiff
open Filter
open YMFlow
variable {N : ℕ} {Ix : Type} [DecidableEq Ix]

/-- The components at `k` of the directions of a list. -/
def atK (k : Ix) (l : List (Ix × Lie N)) : Fin l.length → Lie N := fun m => if (l.get m).1 = k then (l.get m).2 else 0

theorem fieldsL_at (k : Ix) (l : List (Ix × Lie N)) (y : Fin l.length → ℝ) :
    ((0 : Ix → Lie N) + ∑ m, y m • YMFlow.Lib.Taylor.fieldsL l m) k = YMFlow.Lib.Misc.sliceL (atK k l) y := by
  rw [YMFlow.Lib.Misc.sliceL_apply, zero_add, Finset.sum_apply]
  refine Finset.sum_congr rfl fun m _ => ?_
  show y m • (Pi.single (l.get m).1 (l.get m).2 : Ix → Lie N) k = _
  congr 1
  unfold atK
  by_cases h : (l.get m).1 = k
  · rw [if_pos h, ← h, Pi.single_eq_same]
  · rw [if_neg h, Pi.single_eq_of_ne (Ne.symm h)]

theorem SmL_link {f : Lie N → ℝ} {n : ℕ} (hf : ContDiffAt ℝ n f 0) (k : Ix) (l : List (Ix × Lie N)) :
    YMFlow.Lib.Taylor.SmL n (fun A : Ix → Lie N => f (A k)) 0 l := by
  have e : YMFlow.Lib.Taylor.sliceX (fun A : Ix → Lie N => f (A k)) 0 (YMFlow.Lib.Taylor.fieldsL l) = fun y => f (YMFlow.Lib.Misc.sliceL (atK k l) y) :=
    funext fun y => congrArg f (fieldsL_at k l y)
  unfold YMFlow.Lib.Taylor.SmL
  rw [e]
  exact ContDiffAt.comp (0 : Fin l.length → ℝ) (by rw [map_zero]; exact hf) (YMFlow.Lib.Misc.sliceL (atK k l)).contDiff.contDiffAt

theorem dD_link {f : Lie N → ℝ} (k : Ix) (l : List (Ix × Lie N)) (hf : ContDiffAt ℝ l.length f 0) :
    YMFlow.Lib.Taylor.dD (fun A : Ix → Lie N => f (A k)) 0 l = iteratedFDeriv ℝ l.length f 0 (atK k l) := by
  have e : YMFlow.Lib.Taylor.sliceX (fun A : Ix → Lie N => f (A k)) 0 (YMFlow.Lib.Taylor.fieldsL l) = fun y => f (0 + YMFlow.Lib.Misc.sliceL (atK k l) y) :=
    funext fun y => (congrArg f (fieldsL_at k l y)).trans (by rw [zero_add])
  have h0 : ContDiffAt ℝ l.length f (0 + YMFlow.Lib.Misc.sliceL (atK k l) (0 : Fin l.length → ℝ)) := by rw [map_zero, zero_add]; exact hf
  rw [YMFlow.Lib.Taylor.dD_eq, e, YMFlow.Lib.Taylor.iteratedFDeriv_comp_affine _ h0, ContinuousMultilinearMap.compContinuousLinearMap_apply, map_zero, zero_add]
  exact congrArg _ (funext fun m => YMFlow.Lib.Misc.sliceL_single _ m)

theorem dD_link_one {f : Lie N → ℝ} (k : Ix) (a : Ix × Lie N) (hf : ContDiffAt ℝ 1 f 0) :
    YMFlow.Lib.Taylor.dD (fun A : Ix → Lie N => f (A k)) 0 [a] = if a.1 = k then fderiv ℝ f 0 a.2 else 0 := by
  rw [dD_link k [a] (by exact_mod_cast hf)]
  show iteratedFDeriv ℝ 1 f 0 (atK k [a]) = _
  rw [iteratedFDeriv_one_apply]
  show fderiv ℝ f 0 (if a.1 = k then a.2 else 0) = _
  split_ifs <;> simp

theorem dD_link_two {f : Lie N → ℝ} (k : Ix) (a b : Ix × Lie N) (hf : ContDiffAt ℝ 2 f 0) :
    YMFlow.Lib.Taylor.dD (fun A : Ix → Lie N => f (A k)) 0 [a, b] =
      if a.1 = k ∧ b.1 = k then fderiv ℝ (fderiv ℝ f) 0 a.2 b.2 else 0 := by
  rw [dD_link k [a, b] (by exact_mod_cast hf)]
  show iteratedFDeriv ℝ 2 f 0 (atK k [a, b]) = _
  rw [iteratedFDeriv_two_apply]
  show fderiv ℝ (fderiv ℝ f) 0 (if a.1 = k then a.2 else 0) (if b.1 = k then b.2 else 0) = _
  split_ifs with h1 h2 h3 h3 h3 <;> simp_all

end YMFlow.Lib.Ward

namespace YMFlow.Lib.Ward

open scoped Matrix.Norms.Frobenius Topology ContDiff
open Filter
open YMFlow
variable {N : ℕ} {Ix : Type} [DecidableEq Ix]
variable (v : Ix → GLab N → ℝ → Lie N → Lie N) (h : Ix → ℝ → Lie N → ℝ)

/-- `𝒟(k,φ)`. -/
def vD0 (k : Ix × LieIdx N) (φ : GLab N) (t : ℝ) : ℝ := inner ℝ (lieBasis N k.2) (v k.1 φ t 0)

/-- `𝒟_i(k,φ)`. -/
def vD1 (i k : Ix × LieIdx N) (φ : GLab N) (t : ℝ) : ℝ :=
  if i.1 = k.1 then inner ℝ (lieBasis N k.2) (fderiv ℝ (v k.1 φ t) 0 (lieBasis N i.2)) else 0

/-- `𝒟_{ij}(k,φ)`. -/
def vD2 (i j k : Ix × LieIdx N) (φ : GLab N) (t : ℝ) : ℝ :=
  if i.1 = k.1 ∧ j.1 = k.1 then
    inner ℝ (lieBasis N k.2) (fderiv ℝ (fderiv ℝ (v k.1 φ t)) 0 (lieBasis N i.2) (lieBasis N j.2)) else 0

/-- The second derivatives of `-log 𝔥`. -/
def vH2 (i j : Ix × LieIdx N) (t : ℝ) : ℝ :=
  if i.1 = j.1 then fderiv ℝ (fderiv ℝ (h i.1 t)) 0 (lieBasis N i.2) (lieBasis N j.2) else 0

/-- The labels of a list. -/
abbrev dL (i : Ix × LieIdx N) : Ix × Lie N := (i.1, lieBasis N i.2)

end YMFlow.Lib.Ward

namespace YMFlow.Lib.Ward.GaugeV

open scoped Matrix.Norms.Frobenius Topology ContDiff
open Filter
open YMFlow
variable {N : ℕ} {Ix : Type} [DecidableEq Ix]
variable (v : Ix → GLab N → ℝ → Lie N → Lie N) (h : Ix → ℝ → Lie N → ℝ)
variable {v h} {supp : Pt ℤ → Finset Ix}

omit [DecidableEq Ix] in
theorem off0 (g : GaugeV supp v h) {k : Ix × LieIdx N} {φ : GLab N} (hk : k.1 ∉ supp φ.1) (t : ℝ) :
    vD0 v k φ t = 0 := by
  unfold vD0; rw [g.off _ _ t hk, inner_zero_right]

theorem off1 (g : GaugeV supp v h) (i : Ix × LieIdx N) {k : Ix × LieIdx N} {φ : GLab N} (hk : k.1 ∉ supp φ.1) (t : ℝ) :
    vD1 v i k φ t = 0 := by
  unfold vD1; rw [g.off _ _ t hk]; simp

theorem off2 (g : GaugeV supp v h) (i j : Ix × LieIdx N) {k : Ix × LieIdx N} {φ : GLab N} (hk : k.1 ∉ supp φ.1)
    (t : ℝ) : vD2 v i j k φ t = 0 := by
  unfold vD2; rw [g.off _ _ t hk]; simp

omit [DecidableEq Ix] in
theorem cd (g : GaugeV supp v h) (k : Ix) (φ : GLab N) (t : ℝ) (γ : LieIdx N) (n : ℕ) :
    ContDiffAt ℝ n (fun Y => inner ℝ (lieBasis N γ) (v k φ t Y)) 0 :=
  contDiffAt_const.inner ℝ (g.sm k φ t n)

omit [DecidableEq Ix] in
theorem df (g : GaugeV supp v h) (k : Ix) (φ : GLab N) (t : ℝ) :
    ∀ᶠ Y in 𝓝 (0 : Lie N), HasFDerivAt (v k φ t) (fderiv ℝ (v k φ t) Y) Y :=
  ((g.sm k φ t 1).eventually (by simp)).mono fun Y hY => (hY.differentiableAt (by simp)).hasFDerivAt

omit [DecidableEq Ix] in
theorem ddf (g : GaugeV supp v h) (k : Ix) (φ : GLab N) (t : ℝ) :
    HasFDerivAt (fderiv ℝ (v k φ t)) (fderiv ℝ (fderiv ℝ (v k φ t)) 0) 0 :=
  (((g.sm k φ t 2).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt

/-- The list derivatives of the components of `𝒟`. -/
theorem dD0 (g : GaugeV supp v h) (k : Ix × LieIdx N) (φ : GLab N) (t : ℝ) :
    YMFlow.Lib.Taylor.dD (fun A : Ix → Lie N => inner ℝ (lieBasis N k.2) (v k.1 φ t (A k.1))) 0 [] = vD0 v k φ t := by
  have _ := g
  rw [YMFlow.Lib.Taylor.dD_nil]; rfl

theorem dD1 (g : GaugeV supp v h) (i k : Ix × LieIdx N) (φ : GLab N) (t : ℝ) :
    YMFlow.Lib.Taylor.dD (fun A : Ix → Lie N => inner ℝ (lieBasis N k.2) (v k.1 φ t (A k.1))) 0 [dL i] = vD1 v i k φ t := by
  rw [dD_link_one (f := fun Y => inner ℝ (lieBasis N k.2) (v k.1 φ t Y)) k.1 _ (by exact_mod_cast g.cd k.1 φ t k.2 1)]
  unfold vD1
  have e := ((innerSL ℝ (lieBasis N k.2)).hasFDerivAt (x := v k.1 φ t 0)).comp (0 : Lie N) (g.df k.1 φ t).self_of_nhds
  have e2 : fderiv ℝ (fun Y => inner ℝ (lieBasis N k.2) (v k.1 φ t Y)) 0 (lieBasis N i.2) =
      inner ℝ (lieBasis N k.2) (fderiv ℝ (v k.1 φ t) 0 (lieBasis N i.2)) :=
    congrArg (fun L => L (lieBasis N i.2)) (HasFDerivAt.fderiv (f := fun Y => inner ℝ (lieBasis N k.2) (v k.1 φ t Y)) e)
  rw [e2]

theorem dD2 (g : GaugeV supp v h) (i j k : Ix × LieIdx N) (φ : GLab N) (t : ℝ) :
    YMFlow.Lib.Taylor.dD (fun A : Ix → Lie N => inner ℝ (lieBasis N k.2) (v k.1 φ t (A k.1))) 0 [dL i, dL j] = vD2 v i j k φ t := by
  rw [dD_link_two (f := fun Y => inner ℝ (lieBasis N k.2) (v k.1 φ t Y)) k.1 _ _ (by exact_mod_cast g.cd k.1 φ t k.2 2)]
  unfold vD2
  have e : fderiv ℝ (fun Y => inner ℝ (lieBasis N k.2) (v k.1 φ t Y)) =ᶠ[𝓝 0]
      fun Y => (innerSL ℝ (lieBasis N k.2)).comp (fderiv ℝ (v k.1 φ t) Y) := by
    filter_upwards [g.df k.1 φ t] with Y hY
    exact (((innerSL ℝ (lieBasis N k.2)).hasFDerivAt (x := v k.1 φ t Y)).comp Y hY).fderiv
  have e3 := ((ContinuousLinearMap.compL ℝ (Lie N) (Lie N) ℝ (innerSL ℝ (lieBasis N k.2))).hasFDerivAt
    (x := fderiv ℝ (v k.1 φ t) 0)).comp (0 : Lie N) (g.ddf k.1 φ t)
  have e2 : fderiv ℝ (fderiv ℝ fun Y => inner ℝ (lieBasis N k.2) (v k.1 φ t Y)) 0 (lieBasis N i.2) (lieBasis N j.2) =
      inner ℝ (lieBasis N k.2) (fderiv ℝ (fderiv ℝ (v k.1 φ t)) 0 (lieBasis N i.2) (lieBasis N j.2)) := by
    rw [e.fderiv_eq]
    exact congrArg (fun L => L (lieBasis N i.2) (lieBasis N j.2)) (HasFDerivAt.fderiv e3)
  show (if i.1 = k.1 ∧ j.1 = k.1 then _ else 0) = _
  rw [e2]

theorem D2_symm (g : GaugeV supp v h) (i j k : Ix × LieIdx N) (φ : GLab N) (t : ℝ) :
    vD2 v i j k φ t = vD2 v j i k φ t := by
  unfold vD2
  have s : IsSymmSndFDerivAt ℝ (v k.1 φ t) 0 := (g.sm k.1 φ t 2).isSymmSndFDerivAt (by simp)
  by_cases e : i.1 = k.1 ∧ j.1 = k.1
  · rw [if_pos e, if_pos e.symm, s]
  · rw [if_neg e, if_neg fun h => e h.symm]

theorem H2_symm (g : GaugeV supp v h) (i j : Ix × LieIdx N) (t : ℝ) : vH2 h i j t = vH2 h j i t := by
  unfold vH2
  by_cases e : i.1 = j.1
  · have s : IsSymmSndFDerivAt ℝ (h i.1 t) 0 := (g.hsm i.1 t 2).isSymmSndFDerivAt (by simp)
    rw [if_pos e, if_pos e.symm, s, e]
  · rw [if_neg e, if_neg (Ne.symm e)]

end YMFlow.Lib.Ward.GaugeV
