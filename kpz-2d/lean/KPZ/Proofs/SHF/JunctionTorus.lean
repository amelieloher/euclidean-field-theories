module

public import KPZ.Statements.SHF.JunctionMulti
import KPZ.Proofs.SHF.Junction.MultiEnds
import KPZ.Proofs.SHF.Junction.MultiTelescope
import KPZ.Proofs.SHF.Junction.MultiBochner
import KPZ.Proofs.SHF.Junction.TorusEnds
import KPZ.Proofs.SHF.Junction.TorusIdent
import KPZ.Proofs.SHF.Junction.TorusStep
import KPZ.Proofs.Foundations.Maps.Torus

/-!
# Corollary 3.5 of the SHF paper on a torus

Proof of `KPZ.SHF.Multi.partTorus.Stmt` (`paper-shf/sections/03-junction.tex`, Corollary 3.5,
(e.multi), "The same holds on a torus"), by reduction to the proof on the plane
(`JunctionMulti.lean`). Write `m = k + 1`, `A₀ = |f ∘ rep|`, `B = |g ∘ rep|` with `rep = torusRep l`
the representative in the cell (both periodic, after changing `f`, `g` on null subsets of the cell
to make them measurable), and `ψ' = s_f(rep x₀) ψ(rep x) s_g(rep x_m)` (periodic). On `cell^{m+1}`,
`f(x₀) ψ(x) g(x_m) = (A₀(x₀) B(x_m)).toReal ψ'(x)`. The torus kernels are the plane kernels summed
over the periods, and unfolding the cell integrals (`torus_Z_eq`, `torus_Zς_eq`) gives, almost
surely, `𝒵(Φ) = G_0` and `𝒵^ς(Φ) = G_k` with the plane quantities `G_j = multiG … j` for the law of
ends `1_cell(x) A₀(x) p_T(y - x) B(y)`, whose mass `β` is finite (`torus_multiEnds_le`) and positive
unless `f` or `g` vanishes a.e. on the cell (then both sides vanish). The telescoping sum is
bounded as on the plane, with the one-removal bound `torus_steps`, where the third moment of the
mass is bounded through the three-particle semigroup on the torus (`torus_mass_cube`,
`torus_semigroup_pairing`, by lattice averaging of `Strong.semigroupAllTimes`).
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.SHF

/-- The final constant: `k² C_s M² L⁻¹ e^{C_s T} F G ≤ (C k e^{CT})² L⁻¹ F G M²` with
`C = max C_s 1`. -/
private theorem torus_final_const {Cs k M L T F G : ℝ} (hL : 0 < L) (hT : 0 ≤ T)
    (hF : 0 ≤ F) (hG : 0 ≤ G) :
    k ^ 2 * (Cs * M ^ 2 / L * Real.exp (Cs * T) * (F * G)) ≤
      (max Cs 1 * k * Real.exp (max Cs 1 * T)) ^ 2 / L * F * G * M ^ 2 := by
  have hC1 : (1 : ℝ) ≤ max Cs 1 := le_max_right _ _
  have hCs : Cs ≤ max Cs 1 ^ 2 :=
    (le_max_left _ _).trans (by nlinarith)
  have he : Real.exp (Cs * T) ≤ Real.exp (max Cs 1 * T) ^ 2 := by
    rw [sq, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h1 : Cs * T ≤ max Cs 1 * T := mul_le_mul_of_nonneg_right (le_max_left _ _) hT
    have h2 : 0 ≤ max Cs 1 * T := mul_nonneg (zero_le_one.trans hC1) hT
    linarith
  have hX : 0 ≤ k ^ 2 * M ^ 2 * F * G / L :=
    div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg k) (sq_nonneg M)) hF) hG) hL.le
  have hCe : Cs * Real.exp (Cs * T) ≤ max Cs 1 ^ 2 * Real.exp (max Cs 1 * T) ^ 2 := by
    rcases le_or_gt Cs 0 with h | h
    · exact (mul_nonpos_of_nonpos_of_nonneg h (Real.exp_pos _).le).trans
        (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    · exact mul_le_mul hCs he (Real.exp_pos _).le (sq_nonneg _)
  calc k ^ 2 * (Cs * M ^ 2 / L * Real.exp (Cs * T) * (F * G))
      = Cs * Real.exp (Cs * T) * (k ^ 2 * M ^ 2 * F * G / L) := by ring
    _ ≤ max Cs 1 ^ 2 * Real.exp (max Cs 1 * T) ^ 2 * (k ^ 2 * M ^ 2 * F * G / L) :=
        mul_le_mul_of_nonneg_right hCe hX
    _ = _ := by ring

/-- Corollary 3.5 on a torus for measurable `f`, `g`, with `m = k + 1`. -/
private theorem torus_core (η : Mollifier) (V' : ℝ) (hV : 1 ≤ V') : ∃ C : ℝ, 0 < C ∧
    ∀ (d v : ℝ), Window V' d v → ∀ l : ℝ≥0∞, 8 ≤ l → l < ⊤ → ENNReal.ofReal d ≤ l →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
    ∀ (k : ℕ) (τ : Fin (k + 2) → ℝ), StrictMono τ → ∀ ς : ℝ, 0 < ς → ς ≤ 2 →
      (∀ i : Fin (k + 1), 3 * ς / 2 ≤ τ i.succ - τ i.castSucc) →
    ∀ (f g : Plane → ℝ) (ψ : (Fin (k + 2) → Plane) → ℝ) (M : ℝ),
      MemLp f 2 (volume.restrict (cell l)) → MemLp g 2 (volume.restrict (cell l)) →
      Measurable f → Measurable g → Measurable ψ → (∀ x, |ψ x| ≤ M) →
      (∫⁻ ω, ENNReal.ofReal (((∫ x in univ.pi (fun _ : Fin (k + 2) => cell l),
          (∏ i : Fin (k + 1), ∑' β : lattice l,
            (transitionKernel η d v ξ (Icc (τ i.castSucc) (τ i.succ)) (τ i.castSucc) (τ i.succ)
              (x i.castSucc) (x i.succ + β) ω).toReal) *
            (f (x 0) * ψ x * g (x (Fin.last (k + 1))))) -
        ∫ x in univ.pi (fun _ : Fin (k + 2) => cell l),
          (∏ i : Fin (k + 1), if i.val = 0 then
              ∑' β : lattice l,
                (transitionKernel η d v ξ (Icc (τ i.castSucc) (τ i.succ))
                    (τ i.castSucc) (τ i.succ)
                  (x i.castSucc) (x i.succ + β) ω).toReal
            else ∫ x' : Plane, heatKernel ς (x' - x i.castSucc) * ∑' β : lattice l,
              (transitionKernel η d v ξ (Icc (τ i.castSucc + ς) (τ i.succ))
                  (τ i.castSucc + ς) (τ i.succ)
                (x') (x i.succ + β) ω).toReal) *
            (f (x 0) * ψ x * g (x (Fin.last (k + 1))))) ^ 2) ∂P) ≤
        ENNReal.ofReal ((C * k * Real.exp (C * (τ (Fin.last (k + 1)) - τ 0))) ^ 2 /
          (1 + Real.log (2 / ς)) * (∫ x in cell l, f x ^ 2) * (∫ x in cell l, g x ^ 2) *
            M ^ 2) := by
  obtain ⟨Cs, hCs, hsteps⟩ := torus_steps η V' hV
  refine ⟨max Cs 1, lt_max_of_lt_right one_pos, ?_⟩
  intro d v hw l hl8 hlt hdl Ω _ P _ ξ hξ k τ hτ ς hς hς2 hgap f g ψ M hf hg hfm hgm hψ hM
  have hl : 0 < l := (by norm_num : (0 : ℝ≥0∞) < 8).trans_le hl8
  have hc := Maps.measurableSet_cell l
  have hrep := Maps.measurable_torusRep l
  have hT : 0 < τ (Fin.last (k + 1)) - τ 0 := sub_pos.2 (hτ (Fin.last_pos))
  have hL : 0 < 1 + Real.log (2 / ς) := by
    have : 1 ≤ 2 / ς := (one_le_div hς).2 hς2
    linarith [Real.log_nonneg this]
  -- the periodic weights of the ends
  set A₀ : Plane → ℝ≥0∞ := fun y => ENNReal.ofReal |f (torusRep l y)| with hA₀
  set B : Plane → ℝ≥0∞ := fun y => ENNReal.ofReal |g (torusRep l y)| with hBdef
  have hA : Measurable A₀ :=
    ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp (hfm.comp hrep))
  have hB : Measurable B :=
    ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp (hgm.comp hrep))
  have hAper : ∀ y a, a ∈ lattice l → A₀ (y + a) = A₀ y := fun y a ha => by
    simp only [hA₀, torus_rep_add hl hlt y ha]
  have hBper : ∀ y a, a ∈ lattice l → B (y + a) = B y := fun y a ha => by
    simp only [hBdef, torus_rep_add hl hlt y ha]
  set Ā : Plane → ℝ≥0∞ := (cell l).indicator A₀ with hĀ
  have hĀm : Measurable Ā := hA.indicator hc
  have hĀ0 : ∀ x, x ∉ cell l → Ā x = 0 := fun x hx => indicator_of_notMem hx _
  -- the `L²` norms
  have hcellA : ∫⁻ x in cell l, A₀ x ^ 2 = ENNReal.ofReal (∫ x in cell l, f x ^ 2) := by
    rw [← torus_lintegral_sq hf]
    refine setLIntegral_congr_fun hc fun x hx => ?_
    simp only [hA₀, torus_rep_of_mem hl hlt hx]
  have hcellB : ∫⁻ y in cell l, B y ^ 2 = ENNReal.ofReal (∫ x in cell l, g x ^ 2) := by
    rw [← torus_lintegral_sq hg]
    refine setLIntegral_congr_fun hc fun x hx => ?_
    simp only [hBdef, torus_rep_of_mem hl hlt hx]
  have hA2 : ∫⁻ x, Ā x ^ 2 = ∫⁻ x in cell l, A₀ x ^ 2 := by
    rw [← lintegral_indicator hc]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ cell l
    · rw [hĀ, indicator_of_mem hx, indicator_of_mem hx]
    · rw [hĀ, indicator_of_notMem hx, indicator_of_notMem hx, zero_pow two_ne_zero]
  have hF0 : 0 ≤ ∫ x in cell l, f x ^ 2 := integral_nonneg fun x => sq_nonneg _
  have hG0 : 0 ≤ ∫ x in cell l, g x ^ 2 := integral_nonneg fun x => sq_nonneg _
  -- the degenerate case
  by_cases hdeg : (∫⁻ x in cell l, A₀ x ^ 2) = 0 ∨ (∫⁻ y in cell l, B y ^ 2) = 0
  · have hzero {F : Plane → ℝ} (hFm : Measurable F)
        (h : ∫⁻ x in cell l, ENNReal.ofReal |F (torusRep l x)| ^ 2 = 0) :
        F =ᵐ[volume.restrict (cell l)] 0 := by
      have hFm' : Measurable fun x => ENNReal.ofReal |F (torusRep l x)| ^ 2 :=
        (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp
          (hFm.comp hrep))).pow_const 2
      rw [lintegral_eq_zero_iff hFm'] at h
      filter_upwards [h, ae_restrict_mem hc] with x hx hxc
      have hx' : ENNReal.ofReal |F (torusRep l x)| ^ 2 = 0 := hx
      rw [pow_eq_zero_iff two_ne_zero, ENNReal.ofReal_eq_zero, abs_nonpos_iff,
        torus_rep_of_mem hl hlt hxc] at hx'
      exact hx'
    have hvan : ∀ (F : (Fin (k + 2) → Plane) → ℝ),
        ∫ x in univ.pi (fun _ : Fin (k + 2) => cell l),
          F x * (f (x 0) * ψ x * g (x (Fin.last (k + 1)))) = 0 := by
      intro F
      rcases hdeg with h | h
      · rw [torus_integral_congr_ends F ψ (hzero hfm h) (EventuallyEq.refl _ g)]
        simp only [Pi.zero_apply, zero_mul, mul_zero, integral_zero]
      · rw [torus_integral_congr_ends F ψ (EventuallyEq.refl _ f) (hzero hgm h)]
        simp only [Pi.zero_apply, mul_zero, integral_zero]
    simp only [hvan, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      ENNReal.ofReal_zero, lintegral_zero, zero_le]
  rw [not_or] at hdeg
  obtain ⟨hA0, hB0⟩ := hdeg
  have hβ0 : multiEnds Ā B (τ (Fin.last (k + 1)) - τ 0) univ ≠ 0 :=
    multiEnds_univ_ne_zero hĀm hB hT (by rw [hA2]; exact hA0) fun h =>
      hB0 (le_antisymm ((setLIntegral_le_lintegral _ _).trans h.le) zero_le)
  have hβt : multiEnds Ā B (τ (Fin.last (k + 1)) - τ 0) univ ≠ ⊤ :=
    ((torus_multiEnds_le hl hA hB hBper hT).trans_lt (ENNReal.add_lt_top.2
      ⟨by rw [hcellA]; exact ENNReal.ofReal_lt_top,
        by rw [hcellB]; exact ENNReal.ofReal_lt_top⟩)).ne
  have hQ0 : (∫⁻ x, Ā x ^ 2) * (∫⁻ y in cell l, B y ^ 2) ≠ 0 := by
    rw [hA2]
    exact mul_ne_zero hA0 hB0
  have hQt : (∫⁻ x, Ā x ^ 2) * (∫⁻ y in cell l, B y ^ 2) ≠ ⊤ := by
    rw [hA2, hcellA, hcellB]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hgap' (i : Fin (k + 1)) : τ i.castSucc + ς < τ i.succ := by
    have := hgap i
    linarith
  -- the signs go into `ψ`, evaluated at the representatives
  set sf : Plane → ℝ := fun y => if 0 ≤ f y then 1 else -1 with hsf
  set sg : Plane → ℝ := fun y => if 0 ≤ g y then 1 else -1 with hsg
  set ψ' : (Fin (k + 2) → Plane) → ℝ := fun x => sf (torusRep l (x 0)) *
    ψ (fun i => torusRep l (x i)) * sg (torusRep l (x (Fin.last (k + 1)))) with hψ'def
  have hsfm : Measurable sf :=
    Measurable.ite (measurableSet_le measurable_const hfm) measurable_const measurable_const
  have hsgm : Measurable sg :=
    Measurable.ite (measurableSet_le measurable_const hgm) measurable_const measurable_const
  have h0 : Measurable fun x : Fin (k + 2) → Plane => x 0 := measurable_pi_apply 0
  have hlast : Measurable fun x : Fin (k + 2) → Plane => x (Fin.last (k + 1)) :=
    measurable_pi_apply (Fin.last (k + 1))
  have hR : Measurable fun x : Fin (k + 2) → Plane => fun i => torusRep l (x i) :=
    Measurable.of_eval fun i => hrep.comp (measurable_pi_apply i)
  have hψ' : Measurable ψ' :=
    (((hsfm.comp (hrep.comp h0)).mul (hψ.comp hR)).mul (hsgm.comp (hrep.comp hlast)) : _)
  have hM' (x : Fin (k + 2) → Plane) : |ψ' x| ≤ M := by
    simp only [hψ'def, abs_mul]
    calc |sf (torusRep l (x 0))| * |ψ (fun i => torusRep l (x i))| *
          |sg (torusRep l (x (Fin.last (k + 1))))| ≤ 1 * M * 1 :=
          mul_le_mul (mul_le_mul (multi_abs_sign_le _) (hM (fun i => torusRep l (x i)))
            (abs_nonneg _) zero_le_one) (multi_abs_sign_le _) (abs_nonneg _) (mul_nonneg
              zero_le_one ((abs_nonneg _).trans (hM (fun i => torusRep l (x i)))))
      _ = M := by ring
  have hψper : ∀ x β, (∀ i, β i ∈ lattice l) → ψ' (x + β) = ψ' x := by
    intro x β hβ
    simp only [hψ'def, Pi.add_apply, torus_rep_add hl hlt _ (hβ _)]
  have hφ (x : Fin (k + 2) → Plane) (hx : x ∈ univ.pi fun _ : Fin (k + 2) => cell l) :
      f (x 0) * ψ x * g (x (Fin.last (k + 1))) =
        (A₀ (x 0) * B (x (Fin.last (k + 1)))).toReal * ψ' x := by
    have hr (i : Fin (k + 2)) : torusRep l (x i) = x i :=
      torus_rep_of_mem hl hlt (hx i (mem_univ i))
    calc f (x 0) * ψ x * g (x (Fin.last (k + 1)))
        = (sf (x 0) * |f (x 0)|) * ψ x *
            (sg (x (Fin.last (k + 1))) * |g (x (Fin.last (k + 1)))|) := by
          simp only [hsf, hsg, ← multi_sign_mul_abs]
      _ = _ := by
          simp only [hA₀, hBdef, hψ'def, hr, ENNReal.toReal_mul,
            ENNReal.toReal_ofReal (abs_nonneg _)]
          ring
  have hcongr (F : (Fin (k + 2) → Plane) → ℝ) :
      ∫ x in univ.pi (fun _ : Fin (k + 2) => cell l),
        F x * (f (x 0) * ψ x * g (x (Fin.last (k + 1)))) =
      ∫ x in univ.pi (fun _ : Fin (k + 2) => cell l),
        F x * ((A₀ (x 0) * B (x (Fin.last (k + 1)))).toReal * ψ' x) :=
    setIntegral_congr_fun (MeasurableSet.univ_pi fun _ => hc) fun x hx => by rw [hφ x hx]
  -- `𝒵(Φ) = G_0` and `𝒵^ς(Φ) = G_k`
  have hm := hξ.toIsWhiteNoise
  have hZ := torus_Z_eq η (P := P) hm hw.d_pos hw.v_pos.le hdl τ hτ ς hA hB hAper hBper hβ0
    hβt hψ' hM' hψper
  have hZς := torus_Zς_eq η (P := P) hm hw.d_pos hw.v_pos.le hdl τ hτ hς hgap' hA hB hAper
    hBper hβ0 hβt hψ' hM' hψper
  set D : ℕ → Ω → ℝ := fun j ω =>
    multiG η d v ξ τ ς Ā B ψ' j ω - multiG η d v ξ τ ς Ā B ψ' (j + 1) ω with hD
  have hDm (j : ℕ) : Measurable (D j) :=
    (multi_measurable_G η hw.d_pos hw.v_pos.le hl hξ.measurable_uncurry τ ς hĀm hB hψ' j).sub
      (multi_measurable_G η hw.d_pos hw.v_pos.le hl hξ.measurable_uncurry τ ς hĀm hB hψ' (j + 1))
  have htel := multi_sum_sq_lintegral (P := P) D hDm
    (hsteps d v hw l hl8 hlt hdl Ω P ξ hξ k τ hτ ς hς hς2 hgap Ā B hĀm hB hĀ0 hBper hβ0 hβt
      hQ0 hQt ψ' M hψ' hM')
  have hc₁ : 0 ≤ Cs * M ^ 2 / (1 + Real.log (2 / ς)) *
      Real.exp (Cs * (τ (Fin.last (k + 1)) - τ 0)) :=
    mul_nonneg (div_nonneg (mul_nonneg hCs.le (sq_nonneg M)) hL.le) (Real.exp_pos _).le
  rw [hA2, hcellA, hcellB, ← ENNReal.ofReal_mul hF0, ← ENNReal.ofReal_mul hc₁,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (Nat.cast_nonneg _),
    ← ENNReal.ofReal_mul (sq_nonneg _)] at htel
  refine le_of_eq_of_le (lintegral_congr_ae ?_) (htel.trans (ENNReal.ofReal_le_ofReal
    (torus_final_const hL hT.le hF0 hG0)))
  filter_upwards [hZ, hZς] with ω h₁ h₂
  rw [hcongr, hcongr, h₁, h₂]
  congr 2
  exact (Finset.sum_range_sub' (fun j => multiG η d v ξ τ ς Ā B ψ' j ω) k).symm

/-- **Corollary 3.5 (`c.multi`)** of the SHF paper, on a torus. -/
public theorem multi_partTorus : Multi.partTorus.Stmt := by
  intro η V' hV
  obtain ⟨C, hC, hcore⟩ := torus_core η V' hV
  refine ⟨C, hC, ?_⟩
  intro d v hw l hl8 hlt hdl Ω _ P _ ξ hξ m hm τ Δ₀ ς hΔ hgaps hς hςΔ hς2 f g ψ M hf hg hψ hM
    Z Zς
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hτ : StrictMono τ := Fin.strictMono_iff_lt_succ.2 fun i => by
    have := hgaps i
    linarith
  have hgap (i : Fin (k + 1)) : 3 * ς / 2 ≤ τ i.succ - τ i.castSucc := by
    have := hgaps i
    linarith
  set f' := hf.aestronglyMeasurable.mk f with hf'
  set g' := hg.aestronglyMeasurable.mk g with hg'
  have hff' : f =ᵐ[volume.restrict (cell l)] f' := hf.aestronglyMeasurable.ae_eq_mk
  have hgg' : g =ᵐ[volume.restrict (cell l)] g' := hg.aestronglyMeasurable.ae_eq_mk
  have h := hcore d v hw l hl8 hlt hdl Ω P ξ hξ k τ hτ ς hς hς2 hgap f' g' ψ M
    (hf.ae_eq hff') (hg.ae_eq hgg') hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
    hg.aestronglyMeasurable.stronglyMeasurable_mk.measurable hψ hM
  have hk : ((k + 1 : ℕ) : ℝ) - 1 = k := by push_cast; ring
  have hf2 : ∫ x in cell l, f x ^ 2 = ∫ x in cell l, f' x ^ 2 :=
    integral_congr_ae (hff'.mono fun x hx => congrArg (· ^ 2) hx)
  have hg2 : ∫ x in cell l, g x ^ 2 = ∫ x in cell l, g' x ^ 2 :=
    integral_congr_ae (hgg'.mono fun x hx => congrArg (· ^ 2) hx)
  rw [hk, hf2, hg2]
  refine le_of_eq_of_le (lintegral_congr fun ω => ?_) h
  simp only [Z, Zς]
  rw [torus_integral_congr_ends _ ψ hff' hgg', torus_integral_congr_ends _ ψ hff' hgg']

end KPZ.SHF
