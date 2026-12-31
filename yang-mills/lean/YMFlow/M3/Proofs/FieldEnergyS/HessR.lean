module

public import YMFlow.M3.Proofs.FieldEnergyS.HessW
public import YMFlow.Lib.Critical.RAC1

/-!
# l.fieldenergy, stage A5: the coarse terms of the second derivative of `Φ` at `(U^{(t)}, Ũ^{(t)})`

The term of the coarse link `f`, `t ↦ D²ρ(V_f Q_f(·)⁻¹)` at `(U^{(t)}, Ũ^{(t)})` in the links `e, e'` (`rhoT`), is near
`t = 0` the library's `Ψρ2` along the line `t ↦ t (1, Ã)` (`rhoT_eventually`); `Ψρ2` at `A = sX` is `Ψρ2` at `X`
with the time scaled by `s` (`Ψρ2_smul`). So `|[tⁿ] rhoT| ≤ (n!)⁻¹ Cρ (1 + |s|)ⁿ ‖r_e Y‖ ‖r_{e'} Y'‖ (1 + ‖Ã‖)ⁿ`
with one constant `Cρ` for all `f` (`abs_tc_rhoT_le`).
-/

@[expose] public section

noncomputable section

open scoped ENNReal Topology
open Filter Set

namespace YMFlow.M3.Proofs.FieldEnergyS

variable {N : ℕ} {ε : ℝ}

section Rho

variable (K : Construction N ε) (X : Lie N)

/-- The coarse term of the coarse link `f` of the second derivative of `Φ(·, U^{(t)})` at `Ũ^{(t)}`. -/
def rhoT (e e' : Link ℤ) (Y Y' : Lie N) (f : Link ℤ) (t : ℝ) : ℝ :=
  YMFlow.Lib.Taylor.hterm (YMFlow.Lib.Taylor.gρ K (magField X t f) f.2) (coarseZ K.b f.1) (magTilde K.b X t) e e' Y Y'

/-- The line of the coarse term: `t (1, Ã)` restricted to the links of the ball at `f`. -/
def wρ (f : Link ℤ) : ℝ × (YMFlow.Lib.Taylor.XB K → Lie N) :=
  ((1 : ℝ), YMFlow.Lib.Taylor.rB (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) (YMFlow.Lib.Taylor.aT K.b X))

/-- Near `t = 0` the coarse term is `Ψρ2` along the line. -/
theorem rhoT_eventually (e e' : Link ℤ) (Y Y' : Lie N) (f : Link ℤ) :
    rhoT K X e e' Y Y' f =ᶠ[𝓝 0] fun t => YMFlow.Lib.Taylor.Ψρ2 K f.2 (magA1 X f)
      (YMFlow.Lib.Taylor.rv (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) e Y)
      (YMFlow.Lib.Taylor.rv (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) e' Y') (t • wρ K X f) := by
  have hR := (YMFlow.Lib.Taylor.contDiffAt_Rρ K f.2 (magA1 X f) 2).eventually (by simp)
  have hcurve : Tendsto (fun t : ℝ => ((t, ((0 : YMFlow.Lib.Taylor.XB K → Lie N),
      t • YMFlow.Lib.Taylor.rB (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) (YMFlow.Lib.Taylor.aT K.b X))) :
      ℝ × ((YMFlow.Lib.Taylor.XB K → Lie N) × (YMFlow.Lib.Taylor.XB K → Lie N)))) (𝓝 0) (𝓝 0) := by
    have hcn : Continuous fun t : ℝ => ((t, ((0 : YMFlow.Lib.Taylor.XB K → Lie N),
        t • YMFlow.Lib.Taylor.rB (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) (YMFlow.Lib.Taylor.aT K.b X))) :
        ℝ × ((YMFlow.Lib.Taylor.XB K → Lie N) × (YMFlow.Lib.Taylor.XB K → Lie N))) := by fun_prop
    have h0 : ((0 : ℝ), ((0 : YMFlow.Lib.Taylor.XB K → Lie N),
        (0 : ℝ) • YMFlow.Lib.Taylor.rB (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) (YMFlow.Lib.Taylor.aT K.b X))) =
        (0 : ℝ × ((YMFlow.Lib.Taylor.XB K → Lie N) × (YMFlow.Lib.Taylor.XB K → Lie N))) := by
      rw [zero_smul]; rfl
    have := hcn.tendsto 0
    rwa [h0] at this
  filter_upwards [hcurve.eventually hR] with t ht
  have hD : ContDiffAt ℝ 2 (YMFlow.Lib.Taylor.Rρ K f.2 (magA1 X f))
      (t, (0, YMFlow.Lib.Taylor.rB (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) (t • YMFlow.Lib.Taylor.aT K.b X))) := by
    rw [YMFlow.Lib.Taylor.rB_smul]; exact ht
  unfold rhoT
  rw [YMFlow.Lib.Taylor.magTilde_eq, show magField X t f = expSU (t • magA1 X f) from
    YMFlow.Lib.Taylor.magField_eq_expMul X t f,
    YMFlow.Lib.Taylor.hterm_rho_eq K f.2 (magA1 X f) t (coarseZ K.b f.1) (t • YMFlow.Lib.Taylor.aT K.b X) e e' Y Y' hD,
    YMFlow.Lib.Taylor.rB_smul]
  simp only [wρ, Prod.smul_mk, smul_eq_mul, mul_one]

/-- The coarse term is smooth near `t = 0`. -/
theorem contDiffAt_rhoT (e e' : Link ℤ) (Y Y' : Lie N) (f : Link ℤ) (n : ℕ) :
    ContDiffAt ℝ n (rhoT K X e e' Y Y' f) 0 := by
  refine ContDiffAt.congr_of_eventuallyEq ?_ (rhoT_eventually K X e e' Y Y' f)
  have h := YMFlow.Lib.Taylor.contDiffAt_Ψρ2 K f.2 (magA1 X f)
    (YMFlow.Lib.Taylor.rv (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) e Y)
    (YMFlow.Lib.Taylor.rv (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) e' Y') n
  have hl : ContDiff ℝ n (fun t : ℝ => t • wρ K X f) := contDiff_id.smul contDiff_const
  have h' : ContDiffAt ℝ n (YMFlow.Lib.Taylor.Ψρ2 K f.2 (magA1 X f)
      (YMFlow.Lib.Taylor.rv (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) e Y)
      (YMFlow.Lib.Taylor.rv (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) e' Y')) ((0 : ℝ) • wρ K X f) := by
    rw [zero_smul]; exact h
  exact h'.comp (0 : ℝ) hl.contDiffAt

/-- The scaling of the time: `M_s (t, y) = (s t, y)`. -/
def mS (s : ℝ) : ℝ × ((YMFlow.Lib.Taylor.XB K → Lie N) × (YMFlow.Lib.Taylor.XB K → Lie N)) →L[ℝ]
    ℝ × ((YMFlow.Lib.Taylor.XB K → Lie N) × (YMFlow.Lib.Taylor.XB K → Lie N)) :=
  (s • ContinuousLinearMap.fst ℝ ℝ _).prod (ContinuousLinearMap.snd ℝ ℝ _)

theorem Rρ_smul (i : Dir) (s : ℝ) :
    YMFlow.Lib.Taylor.Rρ K i (s • X) = YMFlow.Lib.Taylor.Rρ K i X ∘ mS K s := by
  funext x
  simp only [YMFlow.Lib.Taylor.Rρ, Function.comp_apply, mS, ContinuousLinearMap.prod_apply,
    FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul,
    smul_smul, mul_comm s]

/-- **`Ψρ2` at `A = sX`** is `Ψρ2` at `X` with the time scaled by `s`, near `0`. -/
theorem Ψρ2_smul (i : Dir) (s : ℝ) (β β' : YMFlow.Lib.Taylor.XB K → Lie N) :
    ∀ᶠ x in 𝓝 (0 : ℝ × (YMFlow.Lib.Taylor.XB K → Lie N)),
      YMFlow.Lib.Taylor.Ψρ2 K i (s • X) β β' x = YMFlow.Lib.Taylor.Ψρ2 K i X β β' (s * x.1, x.2) := by
  have hR := (YMFlow.Lib.Taylor.contDiffAt_Rρ K i X 2).eventually (by simp)
  have hc : Continuous fun x : ℝ × (YMFlow.Lib.Taylor.XB K → Lie N) =>
      mS K s (YMFlow.Lib.Taylor.jρ2 K x) := by fun_prop
  have h0 : mS K s (YMFlow.Lib.Taylor.jρ2 K 0) = 0 := by simp
  have ht : Tendsto (fun x : ℝ × (YMFlow.Lib.Taylor.XB K → Lie N) => mS K s (YMFlow.Lib.Taylor.jρ2 K x))
      (𝓝 0) (𝓝 0) := by
    have := hc.tendsto 0; rwa [h0] at this
  filter_upwards [ht.eventually hR] with x hx
  have hj : mS K s (YMFlow.Lib.Taylor.jρ2 K x) = (s * x.1, (0, x.2)) := by
    simp [mS, YMFlow.Lib.Taylor.jρ2_apply]
  unfold YMFlow.Lib.Taylor.Ψρ2
  rw [Rρ_smul, show ((x.1, ((0 : YMFlow.Lib.Taylor.XB K → Lie N), x.2)) :
      ℝ × ((YMFlow.Lib.Taylor.XB K → Lie N) × (YMFlow.Lib.Taylor.XB K → Lie N))) = YMFlow.Lib.Taylor.jρ2 K x from rfl,
    YMFlow.Lib.Critical.iteratedFDeriv_comp_right_at (mS K s) hx, hj, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  show (iteratedFDeriv ℝ 2 (YMFlow.Lib.Taylor.Rρ K i X) (s * x.1, (0, x.2))) _ =
    (iteratedFDeriv ℝ 2 (YMFlow.Lib.Taylor.Rρ K i X) (s * x.1, (0, x.2))) _
  congr 1
  funext j
  fin_cases j <;> simp [mS]

/-- The second derivatives of the coarse term at `A = X`, in the coordinates `(t, v)`. -/
def Gρ (i : Dir) : ℝ × (YMFlow.Lib.Taylor.XB K → Lie N) →
    ContinuousMultilinearMap ℝ (fun _ : Fin 2 =>
      ℝ × ((YMFlow.Lib.Taylor.XB K → Lie N) × (YMFlow.Lib.Taylor.XB K → Lie N))) ℝ :=
  iteratedFDeriv ℝ 2 (YMFlow.Lib.Taylor.Rρ K i X) ∘ YMFlow.Lib.Taylor.jρ2 K

/-- The constant of the coarse terms. -/
def Cρ (n : ℕ) : ℝ := ∑ i : Dir, ‖iteratedFDeriv ℝ n (Gρ K X i) 0‖

theorem Cρ_nonneg (n : ℕ) : 0 ≤ Cρ K X n := Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem contDiffAt_Gρ (i : Dir) (n : ℕ) : ContDiffAt ℝ n (Gρ K X i) 0 := by
  have h1 : ContDiffAt ℝ n (iteratedFDeriv ℝ 2 (YMFlow.Lib.Taylor.Rρ K i X)) (YMFlow.Lib.Taylor.jρ2 K 0) := by
    rw [map_zero]
    exact (YMFlow.Lib.Taylor.contDiffAt_Rρ K i X (n + 2)).iteratedFDeriv_right (by push_cast; exact le_rfl)
  exact h1.comp (0 : ℝ × (YMFlow.Lib.Taylor.XB K → Lie N)) (YMFlow.Lib.Taylor.jρ2 K).contDiff.contDiffAt

theorem norm_iter_Ψρ2_le (i : Dir) (β β' : YMFlow.Lib.Taylor.XB K → Lie N) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (YMFlow.Lib.Taylor.Ψρ2 K i X β β') 0‖ ≤ Cρ K X n * (‖β‖ * ‖β'‖) := by
  set v : Fin 2 → ℝ × ((YMFlow.Lib.Taylor.XB K → Lie N) × (YMFlow.Lib.Taylor.XB K → Lie N)) :=
    ![(0, (β, 0)), (0, (β', 0))]
  set L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 =>
    ℝ × ((YMFlow.Lib.Taylor.XB K → Lie N) × (YMFlow.Lib.Taylor.XB K → Lie N))) ℝ v
  have e1 : YMFlow.Lib.Taylor.Ψρ2 K i X β β' = L ∘ Gρ K X i := rfl
  rw [e1, L.iteratedFDeriv_comp_left (contDiffAt_Gρ K X i n) le_rfl]
  set D := iteratedFDeriv ℝ n (Gρ K X i) 0
  have hG : ‖D‖ ≤ Cρ K X n :=
    Finset.single_le_sum (f := fun i => ‖iteratedFDeriv ℝ n (Gρ K X i) 0‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ i)
  have hn : ∀ γ : YMFlow.Lib.Taylor.XB K → Lie N,
      ‖((0 : ℝ), (γ, (0 : YMFlow.Lib.Taylor.XB K → Lie N)))‖ = ‖γ‖ := fun γ => by
    rw [Prod.norm_def, Prod.norm_def, norm_zero, norm_zero, max_eq_left (norm_nonneg γ),
      max_eq_right (norm_nonneg γ)]
  have hv : ∏ j, ‖v j‖ = ‖β‖ * ‖β'‖ := by
    simp only [v, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hn, hn]
  refine ContinuousMultilinearMap.opNorm_le_bound (mul_nonneg (Cρ_nonneg K X n) (by positivity)) fun m => ?_
  change ‖(D m) v‖ ≤ _
  calc ‖(D m) v‖ ≤ ‖D m‖ * ∏ j, ‖v j‖ := (D m).le_opNorm v
    _ ≤ (‖D‖ * ∏ j, ‖m j‖) * (‖β‖ * ‖β'‖) := by
        rw [hv]; exact mul_le_mul_of_nonneg_right (D.le_opNorm m) (by positivity)
    _ ≤ (Cρ K X n * ∏ j, ‖m j‖) * (‖β‖ * ‖β'‖) := by
        gcongr
    _ = _ := by ring

/-- **The coefficients of a coarse term.** -/
theorem abs_tc_rhoT_le (e e' : Link ℤ) (Y Y' : Lie N) (f : Link ℤ) (n : ℕ) :
    |taylorCoeff n (rhoT K X e e' Y Y' f)| ≤ (n.factorial : ℝ)⁻¹ * Cρ K X n *
      (‖YMFlow.Lib.Taylor.rv (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) e Y‖ *
        ‖YMFlow.Lib.Taylor.rv (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) e' Y'‖) *
      ((1 + |YMFlow.Lib.Critical.sA f|) * (1 + ‖YMFlow.Lib.Taylor.rB (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1)
        (YMFlow.Lib.Taylor.aT K.b X)‖)) ^ n := by
  set β := YMFlow.Lib.Taylor.rv (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) e Y
  set β' := YMFlow.Lib.Taylor.rv (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) e' Y'
  set r := YMFlow.Lib.Taylor.rB (YMFlow.Lib.Taylor.XB K) (coarseZ K.b f.1) (YMFlow.Lib.Taylor.aT K.b X)
  set w' : ℝ × (YMFlow.Lib.Taylor.XB K → Lie N) := (YMFlow.Lib.Critical.sA f, r)
  have hev : rhoT K X e e' Y Y' f =ᶠ[𝓝 0] fun t => YMFlow.Lib.Taylor.Ψρ2 K f.2 X β β' ((t - 0) • w') := by
    have h1 := rhoT_eventually K X e e' Y Y' f
    rw [YMFlow.Lib.Critical.magA1_eq_smul X f] at h1
    have hcn : Continuous fun t : ℝ => t • wρ K X f := by fun_prop
    have hc : Tendsto (fun t : ℝ => t • wρ K X f) (𝓝 0) (𝓝 0) := hcn.tendsto' 0 0 (zero_smul ℝ _)
    filter_upwards [h1, hc.eventually (Ψρ2_smul K X f.2 (YMFlow.Lib.Critical.sA f) β β')] with t ht1 ht2
    rw [ht1, ht2]
    congr 1
    simp only [wρ, w', smul_eq_mul, mul_one, sub_zero, Prod.smul_mk]
    rw [mul_comm]
  rw [YMFlow.Lib.Misc.taylorCoeff_congr hev n]
  have hc := YMFlow.Lib.Taylor.contDiffAt_Ψρ2 K f.2 X β β' n
  have h1 := YMFlow.Lib.Taylor.abs_iteratedDeriv_line_le hc w' 0 (le_refl n)
  have hw : ‖w'‖ ≤ (1 + |YMFlow.Lib.Critical.sA f|) * (1 + ‖r‖) := by
    simp only [w', Prod.norm_def, Real.norm_eq_abs]
    refine max_le ?_ ?_ <;> nlinarith [abs_nonneg (YMFlow.Lib.Critical.sA f), norm_nonneg r]
  have hf0 : (0 : ℝ) ≤ (n.factorial : ℝ)⁻¹ := by positivity
  unfold taylorCoeff
  rw [abs_div, Nat.abs_cast, div_eq_inv_mul, mul_assoc ((n.factorial : ℝ)⁻¹), mul_assoc ((n.factorial : ℝ)⁻¹)]
  refine mul_le_mul_of_nonneg_left (h1.trans ?_) hf0
  have h2 := norm_iter_Ψρ2_le K X f.2 β β' n
  calc ‖iteratedFDeriv ℝ n (YMFlow.Lib.Taylor.Ψρ2 K f.2 X β β') 0‖ * ‖w'‖ ^ n
      ≤ (Cρ K X n * (‖β‖ * ‖β'‖)) * ((1 + |YMFlow.Lib.Critical.sA f|) * (1 + ‖r‖)) ^ n :=
        mul_le_mul h2 (pow_le_pow_left₀ (norm_nonneg _) hw n) (by positivity)
          (mul_nonneg (Cρ_nonneg K X n) (by positivity))
    _ = _ := by ring

end Rho

end YMFlow.M3.Proofs.FieldEnergyS
