module

public import YMFlow.M2.Statements.Linear
public import YMFlow.M1.Defs.Lemmas
public import YMFlow.M456.Proofs.CubeProblem.Order
public import YMFlow.Lib.SUChart.PF1
import YMFlow.Lib.Misc.Misc13

/-!
# x.cubeproblem: `var_m F > 0` and (e.dualdifference)

`F(U) = ρ(U(p))` is continuous and not constant (it is `0` at the flat field and `ρ(g) > 0` at the field
which is `g = diag(-1,-1,1,…,1)` at the first link of `p` and `1` elsewhere), and the law `μ_m` has a
density bounded below with respect to the product of Haar measures, which charges every nonempty open set.
So `var_m F > 0`, `cgm_{*,m} = 1/var_m F` by Lemma l.hs, and (e.dualdifference) (13:132-134) holds.
-/

public section

noncomputable section

open MeasureTheory

namespace YMFlow.M456.Proofs.CubeProblem

open YMFlow

variable {N : ℕ}

/-- A field at which `F = ρ(U(p))` is not `0`, on a torus of side at least two. -/
private theorem exists_plaqRho_ne (hN : 2 ≤ N) (L : ℕ+) (hL : 2 ≤ (L : ℕ)) :
    ∃ U : Field (Torus L) (SU N), plaqRho U ≠ 0 := by
  obtain ⟨g, hg⟩ := YMFlow.Lib.SUChart.exists_rho_pos hN
  classical
  let e₀ : Link (Torus L) := ((0 : Pt (Torus L)), (0 : Dir))
  refine ⟨fun e => if e = e₀ then g else 1, ?_⟩
  have h1 : ((unit (0 : Dir) : Pt (Torus L)), (1 : Dir)) ≠ e₀ := by
    simp [e₀, Prod.ext_iff]
  have hu : (unit (1 : Dir) : Pt (Torus L)) ≠ 0 := by
    intro h0
    have hx := congrFun h0 1
    simp only [unit, Pi.single_eq_same, Pi.zero_apply] at hx
    haveI : Fact (1 < (L : ℕ)) := ⟨by omega⟩
    exact one_ne_zero hx
  have h2 : ((unit (1 : Dir) : Pt (Torus L)), (0 : Dir)) ≠ e₀ := by
    simp only [e₀, ne_eq, Prod.mk.injEq, not_and]
    exact fun h => absurd h hu
  have h3 : ((0 : Pt (Torus L)), (1 : Dir)) ≠ e₀ := by
    simp [e₀, Prod.ext_iff]
  unfold plaqRho hol plaq0 plane12
  simp only [zero_add]
  rw [if_pos rfl, if_neg h1, if_neg h2, if_neg h3]
  simpa using hg.ne'

/-- `F = ρ(U(p))` is in `L²(μ)` for a finite measure. -/
theorem memLp_plaqRho {L : ℕ+} (μ : Measure (Field (Torus L) (SU N))) [IsFiniteMeasure μ] :
    MemLp (plaqRho : Field (Torus L) (SU N) → ℝ) 2 μ := by
  refine MemLp.of_bound ((continuous_rho N).comp (Lib.Misc.continuous_hol (plaq0 L))).aestronglyMeasurable 2 (ae_of_all _ fun U => ?_)
  have h := rho_mem_Icc (hol U (plaq0 L))
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by unfold plaqRho; linarith [h.1], h.2⟩

/-- `var_μ F > 0` for a law of the subsection on a torus of side at least two. -/
theorem var_plaqRho_pos (hN : 2 ≤ N) {L : ℕ+} (hL : 2 ≤ (L : ℕ))
    (μ : Measure (Field (Torus L) (SU N))) (hμ : HS.IsLaw μ) :
    0 < ∫ U, (plaqRho U - ∫ V, plaqRho V ∂μ) ^ 2 ∂μ := by
  obtain ⟨hP, w, a, A, ha, hw, hwb, rfl⟩ := hμ
  set μ' := (HS.haar (Link (Torus L)) N).withDensity fun U => ENNReal.ofReal (w U)
  set E := ∫ V, plaqRho V ∂μ'
  have hint : Integrable (fun U => (plaqRho U - E) ^ 2) μ' :=
    ((memLp_plaqRho μ').sub (memLp_const E)).integrable_sq
  refine lt_of_le_of_ne (integral_nonneg fun U => sq_nonneg _) fun h0 => ?_
  have hae := (integral_eq_zero_iff_of_nonneg (fun U => sq_nonneg (plaqRho U - E)) hint).1 h0.symm
  -- the open set where `F ≠ E` is nonempty
  have hO : IsOpen {U : Field (Torus L) (SU N) | plaqRho U ≠ E} :=
    isOpen_ne_fun ((continuous_rho N).comp (Lib.Misc.continuous_hol (plaq0 L))) continuous_const
  have hne : ({U : Field (Torus L) (SU N) | plaqRho U ≠ E}).Nonempty := by
    obtain ⟨U₁, hU₁⟩ := exists_plaqRho_ne hN L hL
    by_cases h1 : plaqRho (1 : Field (Torus L) (SU N)) = E
    · refine ⟨U₁, fun h => hU₁ ?_⟩
      rw [h, ← h1]
      have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
      simp [plaqRho, hol, rho, hN0]
    · exact ⟨1, h1⟩
  haveI : (haarSU N).IsOpenPosMeasure := by unfold haarSU; infer_instance
  haveI : SigmaFinite (haarSU N) := by
    haveI := isProbabilityMeasure_haarSU N
    infer_instance
  have hpos : HS.haar (Link (Torus L)) N {U | plaqRho U ≠ E} ≠ 0 :=
    haveI : (HS.haar (Link (Torus L)) N).IsOpenPosMeasure :=
      Measure.pi.isOpenPosMeasure (fun _ : Link (Torus L) => haarSU N)
    hO.measure_ne_zero _ hne
  have hzero : μ' {U | plaqRho U ≠ E} = 0 := by
    have h2 : ∀ᵐ U ∂μ', plaqRho U = E := hae.mono fun U hU => by
      have h3 : (plaqRho U - E) ^ 2 = 0 := hU
      exact sub_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h3)
    exact ae_iff.1 h2
  have hd : AEMeasurable (fun U => ENNReal.ofReal (w U)) (HS.haar (Link (Torus L)) N) :=
    (ENNReal.measurable_ofReal.comp hw).aemeasurable
  have hz := (withDensity_apply_eq_zero' (s := {U | plaqRho U ≠ E}) hd).1 hzero
  refine hpos (measure_mono_null (fun U hU => Set.mem_inter ?_ hU) hz)
  exact (ENNReal.ofReal_pos.2 (ha.trans_le (hwb U).1)).ne'

variable {ε : ℝ} {K : Construction N ε}

/-- `μ_m` is a law of the subsection s.hs (p.composed, `ObservedAll`). -/
theorem isLaw_law (hC : M2.Composed.Stmt N ε K) (F : Flow K) (m : ℕ) (hm : F.Def m) :
    HS.IsLaw (F.law m hm) :=
  (hC.2.2 F m (fun _ hk => F.def_of_le hm hk) m le_rfl).1

/-- `cgm_{*,m} = 1/var_m F` with `var_m F > 0` (Lemma l.hs, 13:125). -/
theorem cgmStar_eq (hB : M2.HSBound.Stmt N) (hC : M2.Composed.Stmt N ε K) (F : Flow K) (m : ℕ)
    (hm : F.Def m) (hL : 2 ≤ ((F.side m : ℕ+) : ℕ)) :
    0 < ∫ U, (plaqRho U - ∫ V, plaqRho V ∂(F.law m hm)) ^ 2 ∂(F.law m hm) ∧
      F.cgmStar m hm = ENNReal.ofReal
        (1 / ∫ U, (plaqRho U - ∫ V, plaqRho V ∂(F.law m hm)) ^ 2 ∂(F.law m hm)) := by
  have hlaw := isLaw_law hC F m hm
  haveI := hlaw.1
  have hv := var_plaqRho_pos K.two_le_N hL _ hlaw
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hle⟩ :=
    hB (Link (Torus (F.side m))) (F.law m hm) hlaw plaqRho (memLp_plaqRho _)
  exact ⟨hv, (hle hv).1⟩

/-- (e.dualdifference) (13:132-134), conjunct 7 of the statement. -/
theorem dualdifference (hB : M2.HSBound.Stmt N) (hC : M2.Composed.Stmt N ε K) (F : Flow K)
    (m : ℕ) (hm : F.Def m) (R : ℕ) (hL : 2 ≤ ((F.side m : ℕ+) : ℕ)) (u v : ℝ) :
    2 * F.Jdefect m hm R u v =
      ((F.cgmDir m hm R).toReal - (F.cgmStar m hm).toReal) * u ^ 2 +
        ((F.cgmStar m hm).toReal)⁻¹ * (v - (F.cgmStar m hm).toReal * u) ^ 2 := by
  obtain ⟨hv, he⟩ := cgmStar_eq hB hC F m hm hL
  refine jdefect_eq F m hm R ?_ u v
  rw [he, ENNReal.toReal_ofReal (by positivity)]
  positivity

end YMFlow.M456.Proofs.CubeProblem
