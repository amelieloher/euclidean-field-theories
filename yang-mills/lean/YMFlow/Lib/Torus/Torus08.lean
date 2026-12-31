module

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.PSeries
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import Mathlib.Probability.Independence.CharacteristicFunction
public import Mathlib.Probability.ProductMeasure
public import YMFlow.M1.Statements.Basics
public import YMFlow.M1.Statements.Covariance
public import YMFlow.M1.Statements.Facts
public import YMFlow.M1.Statements.OneStep
public import YMFlow.Lib.LatticeSym.LatticeSym01
public import YMFlow.Lib.Misc.Misc01
public import YMFlow.Lib.Misc.Misc09
public import YMFlow.Lib.Misc.Misc11
public import YMFlow.Lib.OneStep.OneStep01
public import YMFlow.Lib.OneStep.OneStep06
public import YMFlow.Lib.Resolvent.Resolvent04
public import YMFlow.Lib.Resolvent.Resolvent09
public import YMFlow.Lib.SUChart.SUChart06
public import YMFlow.Lib.SUChart.SUChart11
public import YMFlow.Lib.Series.Series01
public import YMFlow.Lib.Taylor.Taylor02
public import YMFlow.Lib.Torus.Torus01
public import YMFlow.Lib.Torus.Torus02
public import YMFlow.Lib.Torus.Torus06

/-!
# YMFlow.Lib.Torus.Torus08

Library subject `Torus`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M1.Proofs.Km.Extend`
- `YMFlow.M1.Proofs.Normal.Torus`
- `YMFlow.M1.Proofs.PerRule.Fam`
- `YMFlow.M1.Proofs.Sbar.LiftGeom`
- `YMFlow.M1.Proofs.Data.Termwise`
- `YMFlow.M1.Proofs.DerivNorm`
- `YMFlow.M1.Proofs.PerRule.Torus`
- `YMFlow.M1.Proofs.Stability.Period`
- `YMFlow.M1.Proofs.Covariance.Law`
- `YMFlow.M1.Proofs.Covariance.Meas`
- `YMFlow.M1.Proofs.Maxwell.FibreP`
- `YMFlow.M1.Proofs.PerRule.Exch`
- `YMFlow.M1.Proofs.Data.Inst`
- `YMFlow.M1.Proofs.Symbols.GreenShift`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Torus

open YMFlow Matrix
open scoped ComplexOrder MatrixOrder

theorem symbolK0_zero : symbolK0 0 = 0 := by
  have h : hvec 0 = 0 := by funext i; simp [hvec]
  simp [symbolK0, hsq, h]

end YMFlow.Lib.Torus

namespace YMFlow.Lib.Torus

open YMFlow YMFlow.LocalTerms
open scoped ENNReal NNReal
variable {N : ℕ}

theorem periodic_pull (L : ℕ+) (σ : PointSym) (U : Field (Torus L) (SU N)) :
    periodic L ((σ.toSym : Sym (Torus L)).pull U) = (σ.toSym : Sym ℤ).pull (periodic L U) := by
  funext ⟨x, i⟩
  show ((σ.toSym : Sym (Torus L)).pull U) (proj L x, i) = _
  simp only [Sym.pull, YMFlow.Lib.LatticeSym.applyLink_gen]
  by_cases h : σ.2 (σ.1 i) = true
  · simp [h, periodic, projLink, YMFlow.Lib.Misc.proj_sub, YMFlow.Lib.LatticeSym.proj_ap, YMFlow.Lib.Misc.proj_unit]
  · simp [h, periodic, projLink, YMFlow.Lib.LatticeSym.proj_ap]

theorem translate_pull {G : Type} [Group G] (σ : PointSym) (z : Pt ℤ) (V : Field ℤ G) :
    (σ.toSym : Sym ℤ).pull (translate (YMFlow.Lib.LatticeSym.ap σ z) V) = translate z ((σ.toSym : Sym ℤ).pull V) := by
  funext ⟨y, i⟩
  simp only [Sym.pull, YMFlow.Lib.LatticeSym.applyLink_gen, translate, YMFlow.Lib.LatticeSym.ap_add]
  by_cases h : σ.2 (σ.1 i) = true
  · simp only [h, if_true, Bool.false_eq_true, if_false]
    rw [sub_add_eq_add_sub]
  · simp [h]

theorem translate_periodic_congr (L : ℕ+) {z z' : Pt ℤ} (h : proj L z = proj L z')
    (U : Field (Torus L) (SU N)) : translate z (periodic L U) = translate z' (periodic L U) := by
  funext ⟨y, i⟩
  simp [translate, periodic, projLink, YMFlow.Lib.Misc.proj_add, h]

/-- The point permutation of the torus. -/
def apEquiv (L : ℕ+) (σ : PointSym) : Pt (Torus L) ≃ Pt (Torus L) where
  toFun := YMFlow.Lib.LatticeSym.ap (inversePointSym σ)
  invFun := YMFlow.Lib.LatticeSym.ap σ
  left_inv x := by rw [← YMFlow.Lib.LatticeSym.ap_mul, YMFlow.Lib.LatticeSym.inv_mulPS, YMFlow.Lib.LatticeSym.ap_id]
  right_inv x := by rw [← YMFlow.Lib.LatticeSym.ap_mul, YMFlow.Lib.LatticeSym.mulPS_inv, YMFlow.Lib.LatticeSym.ap_id]

theorem summable_Xs {c : ℝ} {Cj : ℕ → ℝ} (W : LocalTerms N c Cj) (σ : PointSym)
    (V : Field ℤ (SU N)) : Summable fun Y : Finset (Link ℤ) => W.a (YMFlow.Lib.OneStep.Xs σ Y) V :=
  ((YMFlow.Lib.LatticeSym.setEquiv (inversePointSym σ)).summable_iff (f := fun X => W.a X V)).2 (YMFlow.Lib.OneStep.summable_a W V).of_norm

theorem tsum_avg {ι β : Type} [Fintype ι] (r : ℝ) (f g : ι → β → ℝ) (hf : ∀ i, Summable (f i))
    (hg : ∀ i, Summable (g i)) :
    ∑' b, r * ∑ i, (f i b - g i b) = r * ∑ i, (∑' b, f i b - ∑' b, g i b) := by
  rw [tsum_mul_left, Summable.tsum_finsetSum (fun i _ => (hf i).sub (hg i))]
  congr 1
  exact Finset.sum_congr rfl fun i _ => (hf i).tsum_sub (hg i)

theorem one_translate_periodic (L : ℕ+) (x : Pt ℤ) :
    translate x (periodic L (1 : Field (Torus L) (SU N))) = 1 := rfl

end YMFlow.Lib.Torus

namespace YMFlow.Lib.Torus

open scoped Matrix.Norms.Frobenius
variable {N : ℕ} {R : Type} [CommRing R] [DecidableEq R]

theorem chart_series {ι : Type} (Y : Finset (Link R)) (g : ι → Field R (SU N) → ℝ)
    (hdep : ∀ i, DependsOn (g i) (Y : Set (Link R)))
    (hCk : ∀ i, IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) (g i) Y) (M : ℕ → ι → ℝ)
    (hM : ∀ n i (V : Field R (SU N)) m, m ≤ n → ‖derivX (g i) Y V m‖ ≤ M n i)
    (hsum : ∀ n, Summable (M n)) (V : Field R (SU N)) :
    (∀ n : ℕ, ContDiffAt ℝ n (fun b => ∑' i, chart (g i) Y V b) 0) ∧
    (∀ k : ℕ, iteratedFDeriv ℝ k (fun b => ∑' i, chart (g i) Y V b) 0 =
      ∑' i, iteratedFDeriv ℝ k (chart (g i) Y V) 0) ∧
    (∀ k : ℕ, Summable fun i => ‖iteratedFDeriv ℝ k (chart (g i) Y V) 0‖) := by
  have main : ∀ n : ℕ, ContDiffAt ℝ n (fun b => ∑' i, chart (g i) Y V b) 0 ∧
      (∀ k ≤ n, iteratedFDeriv ℝ k (fun b => ∑' i, chart (g i) Y V b) 0 =
        ∑' i, iteratedFDeriv ℝ k (chart (g i) Y V) 0) ∧
      (∀ k ≤ n, Summable fun i => ‖iteratedFDeriv ℝ k (chart (g i) Y V) 0‖) := by
    intro n
    obtain ⟨r, hr, C, hC0, hB⟩ := YMFlow.Lib.SUChart.exists_chart_bound (N := N) n
    have hb : ∀ i, ∀ b ∈ Metric.ball (0 : Y → Lie N) r, ContDiffAt ℝ n (chart (g i) Y V) b ∧
        ∀ k ≤ n, ‖iteratedFDeriv ℝ k (chart (g i) Y V) b‖ ≤ C * M n i := fun i b hb' =>
      hB R Y (g i) (hdep i) (hCk i) V (M n i) (fun V' m hm => hM n i V' m hm) b
        (by simpa using hb')
    have hsm : ∀ k ≤ n, Summable (fun i => C * M n i) := fun k _ => (hsum n).mul_left C
    obtain ⟨h1, h2⟩ := YMFlow.Lib.Series.iteratedFDeriv_tsum_ball hr n (fun i b hb' => (hb i b hb').1)
      (v := fun _ i => C * M n i) hsm (fun k hk i b hb' => (hb i b hb').2 k hk)
    refine ⟨h2, fun k hk => ?_, fun k hk => ?_⟩
    · exact h1 k hk 0 (Metric.mem_ball_self hr)
    · exact Summable.of_nonneg_of_le (fun i => norm_nonneg _)
        (fun i => (hb i 0 (Metric.mem_ball_self hr)).2 k hk) (hsm k hk)
  refine ⟨fun n => (main n).1, fun k => (main k).2.1 k le_rfl, fun k => (main k).2.2 k le_rfl⟩

end YMFlow.Lib.Torus

namespace YMFlow.Lib.Torus

open YMFlow
open scoped ENNReal NNReal
variable {N : ℕ} {L : ℕ+}

theorem ldist_le_sdiam {R : Type} [CommRing R] [DecidableEq R] [CoordAbs R] {X : Finset (Link R)}
    {e e' : Link R} (he : e ∈ X) (he' : e' ∈ X) : ldist e e' ≤ sdiam X :=
  by
  unfold sdiam
  exact Finset.le_sup (f := fun ee : Link R × Link R => ldist ee.1 ee.2) (b := (e, e'))
    (Finset.mem_product.2 ⟨he, he'⟩)

end YMFlow.Lib.Torus

namespace YMFlow.Lib.Torus

open scoped ENNReal
open YMFlow
variable {N : ℕ}

theorem torusTermwise_of_bounds {L : ℕ+} (d : Decomp (Torus L) N)
    (f : Field (Torus L) (Lie N) → ℝ) (hreal : d.RealizesOn Set.univ f)
    (hsm : ∀ i, SmoothSlices 6 (d.term i))
    (hb : ∀ (k : ℕ) (A : Field (Torus L) (Lie N)) (es : Fin k → Link (Torus L)) (Xs : Fin k → Lie N),
      ∃ v : ℕ → d.ι → ℝ, (∀ j, j ≤ 6 → Summable (v j)) ∧ ∀ j, j ≤ 6 → ∀ i t,
        ‖iteratedFDeriv ℝ j (fun t : Fin k → ℝ => d.term i (A + ∑ l, t l • atLink (es l) (Xs l))) t‖ ≤
          v j i) :
    Data.TorusTermwise d f := by
  have hF : ∀ (k : ℕ) (A : Field (Torus L) (Lie N)) (es : Fin k → Link (Torus L)) (Xs : Fin k → Lie N),
      (fun t : Fin k → ℝ => f (A + ∑ l, t l • atLink (es l) (Xs l))) =
        fun t => ∑' i, d.term i (A + ∑ l, t l • atLink (es l) (Xs l)) :=
    fun k A es Xs => funext fun t => ((hreal _ (Set.mem_univ _)).2.tsum_eq).symm
  have key : ∀ (k : ℕ) (A : Field (Torus L) (Lie N)) (es : Fin k → Link (Torus L)) (Xs : Fin k → Lie N)
      (j : ℕ), j ≤ 6 → ∀ x, iteratedFDeriv ℝ j (fun t : Fin k → ℝ => f (A + ∑ l, t l • atLink (es l) (Xs l))) x =
        ∑' i, iteratedFDeriv ℝ j (fun t : Fin k → ℝ => d.term i (A + ∑ l, t l • atLink (es l) (Xs l))) x ∧
      Summable fun i => iteratedFDeriv ℝ j (fun t : Fin k → ℝ => d.term i (A + ∑ l, t l • atLink (es l) (Xs l))) x := by
    intro k A es Xs j hj x
    obtain ⟨v, hv, hvb⟩ := hb k A es Xs
    have hs : Summable fun i => iteratedFDeriv ℝ j (fun t : Fin k → ℝ => d.term i (A + ∑ l, t l • atLink (es l) (Xs l))) x :=
      Summable.of_norm_bounded (hv j hj) fun i => hvb j hj i x
    refine ⟨?_, hs⟩
    rw [hF k A es Xs]
    have := iteratedFDeriv_tsum (𝕜 := ℝ) (N := (6 : ℕ∞))
      (f := fun i (t : Fin k → ℝ) => d.term i (A + ∑ l, t l • atLink (es l) (Xs l)))
      (v := v) (fun i => by exact_mod_cast hsm i k A es Xs)
      (fun m hm => hv m (by exact_mod_cast hm))
      (fun m i t hm => hvb m (by exact_mod_cast hm) i t) (k := j) (by exact_mod_cast hj)
    exact congrFun this x
  refine ⟨hreal, ?_, hsm, ?_⟩
  · intro k A es Xs
    obtain ⟨v, hv, hvb⟩ := hb k A es Xs
    rw [hF k A es Xs]
    have := contDiff_tsum (𝕜 := ℝ) (N := (6 : ℕ∞))
      (f := fun i (t : Fin k → ℝ) => d.term i (A + ∑ l, t l • atLink (es l) (Xs l)))
      (v := v) (fun i => by exact_mod_cast hsm i k A es Xs)
      (fun m hm => hv m (by exact_mod_cast hm))
      (fun m i t hm => hvb m (by exact_mod_cast hm) i t)
    exact_mod_cast this
  · intro j hj1 hj6 A es Xs
    obtain ⟨v, hv, hvb⟩ := hb j A es Xs
    have hu : ∀ i, |dirDeriv (d.term i) A es Xs| ≤ v j i := fun i =>
      (abs_units_le _).trans (hvb j hj6 i 0)
    refine ⟨Summable.of_norm_bounded (hv j hj6) fun i => by simpa using hu i, ?_⟩
    have hsum := (key j A es Xs j hj6 0).2
    have hh := hsum.hasSum
    have e := (key j A es Xs j hj6 0).1
    have := hh.mapL (ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => (Fin j → ℝ)) ℝ
      (fun i => Pi.single i 1))
    unfold Decomp.FormalDeriv dirDeriv
    rw [e]
    simpa using this

end YMFlow.Lib.Torus

namespace YMFlow.Lib.Torus

theorem DerivNorm_proof : ∀ (N : ℕ), (_root_.YMFlow.Commutant.Stmt N) → _root_.YMFlow.DerivNorm.Stmt N := by
  intro N hC
  refine ⟨fun l hl ν hν => ⟨YMFlow.Lib.Resolvent.const ν l, YMFlow.Lib.Resolvent.const_pos hν l, fun a _ _ hw => YMFlow.Lib.Resolvent.part1 hl hν a hw⟩, ?_⟩
  intro a hdep hCk hg
  exact ⟨coverForm_one_eq_zero hC a hCk hg,
    fun hsum L => torus_hasFDerivAt hC a hdep hCk hg hsum L⟩

end YMFlow.Lib.Torus

namespace YMFlow.Lib.Torus

open scoped Matrix.Norms.Frobenius ENNReal
variable {N : ℕ} {L : ℕ+} {c : ℝ} {Cj : ℕ → ℝ}

/-- All the links of the torus, as a finite set. -/
abbrev UL (L : ℕ+) : Finset (Link (Torus L)) := Finset.univ

/-- The term `a_X(θ_x per U)` of the torus sum. -/
def tTerm (a : Finset (Link ℤ) → Field ℤ (SU N) → ℝ) (L : ℕ+) (x : Pt (Torus L)) (X : Finset (Link ℤ))
    (U : Field (Torus L) (SU N)) : ℝ :=
  a X (translate (liftPt x) (periodic L U))

/-- The field `θ_x per U` of `ℤ⁴`, read through `φ`. -/
theorem translate_periodic (x : Pt (Torus L)) (U : Field (Torus L) (SU N)) :
    translate (liftPt x) (periodic L U) = fun e => U (YMFlow.Lib.SUChart.tau L x e) := rfl

/-- The linear map `b ↦ (b_{φ(e)})_{e ∈ X}`. -/
def readL (N : ℕ) (L : ℕ+) (x : Pt (Torus L)) (X : Finset (Link ℤ)) :
    (UL L → Lie N) →L[ℝ] (X → Lie N) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun b e => b ⟨YMFlow.Lib.SUChart.tau L x e.1, Finset.mem_univ _⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

theorem norm_readL_le (x : Pt (Torus L)) (X : Finset (Link ℤ)) : ‖readL N L x X‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun b => ?_
  rw [one_mul]
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun e => norm_le_pi_norm b _

theorem chart_tTerm (a : Finset (Link ℤ) → Field ℤ (SU N) → ℝ) (x : Pt (Torus L))
    (X : Finset (Link ℤ)) (hdep : DependsOn (a X) (X : Set (Link ℤ))) (U : Field (Torus L) (SU N)) :
    chart (tTerm a L x X) (UL L) U =
      chart (a X) X (fun e => U (YMFlow.Lib.SUChart.tau L x e)) ∘ readL N L x X := by
  funext b
  unfold chart tTerm
  apply hdep
  intro e he
  have he' : e ∈ X := he
  simp only [expMul, extendZero, translate_periodic, dif_pos he', dif_pos (Finset.mem_univ _)]
  rfl

/-- The chart of a term of the torus sum is `C^∞`, and its derivatives are bounded as for `a_X`. -/
theorem isCk_tTerm (W : LocalTerms N c Cj) (x : Pt (Torus L)) (X : Finset (Link ℤ)) :
    IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) (tTerm W.a L x X) (UL L) := by
  intro U
  rw [chart_tTerm W.a x X (W.dep X) U]
  have := (W.smooth X) (fun e => U (YMFlow.Lib.SUChart.tau L x e))
  exact (by simpa using this : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) _ (readL N L x X 0)).comp 0
    (readL N L x X).contDiff.contDiffAt

theorem norm_derivX_tTerm_le (W : LocalTerms N c Cj) (x : Pt (Torus L)) (X : Finset (Link ℤ))
    (V : Field (Torus L) (SU N)) {n m : ℕ} (hm : m ≤ n) :
    ‖derivX (tTerm W.a L x X) (UL L) V m‖ ≤ (cNorm (W.a X) X n).toReal := by
  set V' : Field ℤ (SU N) := fun e => V (YMFlow.Lib.SUChart.tau L x e) with hV'
  have hF : ContDiffAt ℝ m (chart (W.a X) X V') (readL N L x X 0) := by
    rw [map_zero]
    exact ((W.smooth X) V').of_le (by exact_mod_cast le_top)
  have e1 : derivX (tTerm W.a L x X) (UL L) V m =
      iteratedFDeriv ℝ m (chart (W.a X) X V' ∘ readL N L x X) 0 := by
    unfold derivX
    rw [chart_tTerm W.a x X (W.dep X) V]
  rw [e1, YMFlow.Lib.Taylor.iteratedFDeriv_comp_clm_at (readL N L x X) hF le_rfl]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have hp : ∏ _l : Fin m, ‖readL N L x X‖ ≤ 1 :=
    Finset.prod_le_one (fun _ _ => ContinuousLinearMap.opNorm_nonneg _) (fun _ _ => norm_readL_le x X)
  calc _ ≤ ‖iteratedFDeriv ℝ m (chart (W.a X) X V') (readL N L x X 0)‖ * 1 :=
        mul_le_mul_of_nonneg_left hp (norm_nonneg _)
    _ ≤ _ := by
      rw [mul_one, map_zero]
      exact YMFlow.Lib.Taylor.norm_derivX_le_cNorm_PerRule (YMFlow.Lib.OneStep.cNorm_ne_top W X n) V' hm

theorem dependsOn_univ (f : Field (Torus L) (SU N) → ℝ) : DependsOn f ((UL L : Finset _) : Set _) := by
  intro U U' h
  have : U = U' := funext fun e => h e (Finset.mem_coe.2 (Finset.mem_univ e))
  rw [this]

/-- The series over `X` of the terms at one `x`: the chart is `C^∞` and the jets are the sums of the jets. -/
theorem torus_series (W : LocalTerms N c Cj) (x : Pt (Torus L)) (U : Field (Torus L) (SU N)) :
    (∀ n : ℕ, ContDiffAt ℝ n (fun b => ∑' X, chart (tTerm W.a L x X) (UL L) U b) 0) ∧
    (∀ k : ℕ, iteratedFDeriv ℝ k (fun b => ∑' X, chart (tTerm W.a L x X) (UL L) U b) 0 =
      ∑' X, iteratedFDeriv ℝ k (chart (tTerm W.a L x X) (UL L) U) 0) ∧
    (∀ k : ℕ, Summable fun X => ‖iteratedFDeriv ℝ k (chart (tTerm W.a L x X) (UL L) U) 0‖) :=
  chart_series (UL L) (fun X => tTerm W.a L x X) (fun _ => dependsOn_univ _)
    (fun X => isCk_tTerm W x X) (fun n X => (cNorm (W.a X) X n).toReal)
    (fun _ X V _ hm => norm_derivX_tTerm_le W x X V hm) (fun n => YMFlow.Lib.OneStep.summable_cNorm W n) U

theorem chart_torusSum (W : LocalTerms N c Cj) (U : Field (Torus L) (SU N)) :
    chart (torusSum (L := L) W.a) (UL L) U =
      fun b => ∑ x : Pt (Torus L), ∑' X, chart (tTerm W.a L x X) (UL L) U b := rfl

theorem isCk_torusSum (W : LocalTerms N c Cj) :
    IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) (torusSum (L := L) W.a) (UL L) := by
  intro U
  refine contDiffAt_infty.2 fun n => ?_
  rw [chart_torusSum]
  exact ContDiffAt.sum fun x _ => (torus_series W x U).1 n

theorem iteratedFDeriv_chart_torusSum (W : LocalTerms N c Cj) (U : Field (Torus L) (SU N)) (k : ℕ) :
    iteratedFDeriv ℝ k (chart (torusSum (L := L) W.a) (UL L) U) 0 =
      ∑ x : Pt (Torus L), ∑' X, iteratedFDeriv ℝ k (chart (tTerm W.a L x X) (UL L) U) 0 := by
  rw [chart_torusSum, iteratedFDeriv_fun_sum_apply fun x _ => (torus_series W x U).1 k]
  exact Finset.sum_congr rfl fun x _ => (torus_series W x U).2.1 k

end YMFlow.Lib.Torus

namespace YMFlow.Lib.Torus

open YMFlow Matrix

theorem reduce_kbox (k : Dir → ℝ) :
    ∃ k' : Dir → ℝ, k' ∈ kbox ∧ (∀ a, |k' a| ≤ |k a|) ∧ ∀ a, ∃ n : ℤ, k' a = k a + 2 * Real.pi * n := by
  have hpi := Real.pi_pos
  have h : ∀ a, ∃ x : ℝ, -Real.pi ≤ x ∧ x ≤ Real.pi ∧ |x| ≤ |k a| ∧ ∃ n : ℤ, x = k a + 2 * Real.pi * n := by
    intro a
    by_cases hk : |k a| ≤ Real.pi
    · exact ⟨k a, (abs_le.1 hk).1, (abs_le.1 hk).2, le_rfl, 0, by simp⟩
    · push Not at hk
      refine ⟨k a - 2 * Real.pi * round (k a / (2 * Real.pi)), ?_, ?_, ?_, -round (k a / (2 * Real.pi)), by push_cast; ring⟩
      · have := abs_sub_round (k a / (2 * Real.pi))
        have h2 : k a - 2 * Real.pi * round (k a / (2 * Real.pi)) =
            2 * Real.pi * (k a / (2 * Real.pi) - round (k a / (2 * Real.pi))) := by field_simp
        rw [h2]; nlinarith [(abs_le.1 this).1]
      · have := abs_sub_round (k a / (2 * Real.pi))
        have h2 : k a - 2 * Real.pi * round (k a / (2 * Real.pi)) =
            2 * Real.pi * (k a / (2 * Real.pi) - round (k a / (2 * Real.pi))) := by field_simp
        rw [h2]; nlinarith [(abs_le.1 this).2]
      · have := abs_sub_round (k a / (2 * Real.pi))
        have h2 : k a - 2 * Real.pi * round (k a / (2 * Real.pi)) =
            2 * Real.pi * (k a / (2 * Real.pi) - round (k a / (2 * Real.pi))) := by field_simp
        rw [h2, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
        nlinarith [(abs_le.1 this).1, (abs_le.1 this).2]
  choose x hx1 hx2 hx3 hx4 using h
  exact ⟨x, (YMFlow.Lib.Misc.mem_kbox_iff x).2 fun a => ⟨hx1 a, hx2 a⟩, hx3, hx4⟩

theorem kEuc_le_of_abs_le {k k' : Dir → ℝ} (h : ∀ a, |k' a| ≤ |k a|) : kEuc k' ≤ kEuc k := by
  unfold kEuc
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun a _ => ?_)
  rw [← sq_abs (k' a), ← sq_abs (k a)]
  exact pow_le_pow_left₀ (abs_nonneg _) (h a) 2

theorem symbolK_period (K : Kern) (k k' : Dir → ℝ) (h : ∀ a, ∃ n : ℤ, k' a = k a + 2 * Real.pi * n) :
    K.symbolK k' = K.symbolK k := by
  ext i i'
  unfold Kern.symbolK
  simp only [Matrix.of_apply]
  refine tsum_congr fun z => ?_
  congr 1
  have : Complex.I * ∑ a, (k' a : ℂ) * (z a : ℂ) =
      Complex.I * ∑ a, (k a : ℂ) * (z a : ℂ) +
        ((∑ a, (Classical.choose (h a) * z a : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    have hk : ∀ a, (k' a : ℂ) = (k a : ℂ) + 2 * Real.pi * (Classical.choose (h a) : ℤ) := by
      intro a
      have := Classical.choose_spec (h a)
      exact_mod_cast this
    simp only [hk]
    push_cast
    simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem symbolK_sub (X Y : Kern) (hX : ∀ i i' : Dir, Summable fun z : Pt ℤ => |X (0, i) (z, i')|)
    (hY : ∀ i i' : Dir, Summable fun z : Pt ℤ => |Y (0, i) (z, i')|) (k : Dir → ℝ) :
    (X - Y).symbolK k = X.symbolK k - Y.symbolK k := by
  ext i i'
  simp only [symbolK_apply, Matrix.sub_apply]
  have h1 : Summable fun z : Pt ℤ => (X (0, i) (z, i') : ℂ) * ewave k z :=
    Summable.of_norm_bounded (hX i i') (fun z => by
      rw [norm_mul, norm_ewave, mul_one, Complex.norm_real, Real.norm_eq_abs])
  have h2 : Summable fun z : Pt ℤ => (Y (0, i) (z, i') : ℂ) * ewave k z :=
    Summable.of_norm_bounded (hY i i') (fun z => by
      rw [norm_mul, norm_ewave, mul_one, Complex.norm_real, Real.norm_eq_abs])
  rw [← h1.tsum_sub h2]
  refine tsum_congr fun z => ?_
  simp [sub_mul]

end YMFlow.Lib.Torus

namespace YMFlow.Lib.Torus

open MeasureTheory ProbabilityTheory YMFlow Filter
open scoped Matrix ENNReal Topology
variable {N : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {j : ℕ}
variable (A Γ : Fin j → Kern) (enum : ℕ → Link ℤ) {l : ℕ} (es : Fin l → Link ℤ)
  (t : EuclideanSpace ℝ (Fin l × LieIdx N)) (n : ℕ)

theorem row_bound {A : Kern} {R : ℝ} (h : RowB A R) (e g : Link ℤ) : |A e g| ≤ R :=
  ((h e).1.le_tsum g (fun _ _ => abs_nonneg _)).trans (h e).2

end YMFlow.Lib.Torus

namespace YMFlow.Lib.Torus

open YMFlow MeasureTheory
open scoped Matrix

theorem exp_eq_ewave (k : Dir → ℝ) (z : Pt ℤ) :
    Complex.exp (Complex.I * ∑ a, (k a : ℂ) * (z a : ℂ)) = ewave k z := by
  unfold ewave kdot
  congr 1
  push_cast
  ring

theorem continuous_symbolK_entry {Y : Kern} {R : ℝ} (hY : RowB Y R) (i i' : Dir) :
    Continuous fun k : Dir → ℝ => Y.symbolK k i i' := by
  have hinj : Function.Injective fun z : Pt ℤ => ((z, i') : Link ℤ) := fun a b h => (Prod.mk.inj h).1
  have hs : Summable fun z : Pt ℤ => |Y (0, i) (z, i')| := ((hY (0, i)).1).comp_injective hinj
  simp only [Kern.symbolK, Matrix.of_apply]
  refine continuous_tsum (u := fun z => |Y (0, i) (z, i')|) (fun z => ?_) hs (fun z k => ?_)
  · have : Continuous fun k : Dir → ℝ => ewave k z := YMFlow.Lib.Misc.continuous_wave z
    simp only [exp_eq_ewave]
    fun_prop
  · rw [exp_eq_ewave, norm_mul, YMFlow.Lib.Misc.norm_wave, mul_one, Complex.norm_real, Real.norm_eq_abs]

end YMFlow.Lib.Torus

namespace YMFlow.Lib.Torus

open Set Metric Filter Topology MeasureTheory
open YMFlow

/-- The radius of the discs for the regular part. -/
def rA (w0 : ℝ) : ℝ := min w0 1 / 2

end YMFlow.Lib.Torus

namespace YMFlow.Lib.Torus

open Set Metric Filter Topology MeasureTheory
open YMFlow
variable {b r m : ℕ} {w0 CA ρ2 wa CE Cb ρ : ℝ} {y : Fin 3 → ℝ}

theorem rA_pos (hw : 0 < w0) : 0 < rA w0 := by
  unfold rA; have := lt_min hw one_pos; positivity

end YMFlow.Lib.Torus

namespace YMFlow.Lib.Torus

open scoped Matrix.Norms.Frobenius ENNReal
variable {N : ℕ} {L : ℕ+} {c : ℝ} {Cj : ℕ → ℝ}

/-- The chart derivative of the torus sum at a field is the sum of those of the terms. -/
theorem derivX_torusSum (W : LocalTerms N c Cj) (U : Field (Torus L) (SU N)) (l : ℕ)
    (v : Fin l → (UL L → Lie N)) :
    derivX (torusSum (L := L) W.a) (UL L) U l v =
      ∑ x : Pt (Torus L), ∑' X, derivX (tTerm W.a L x X) (UL L) U l v := by
  unfold derivX
  rw [iteratedFDeriv_chart_torusSum, sum_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hs : Summable fun X => iteratedFDeriv ℝ l (chart (tTerm W.a L x X) (UL L) U) 0 :=
    ((torus_series W x U).2.2 l).of_norm
  exact (ContinuousMultilinearMap.tsum_eval hs v)

end YMFlow.Lib.Torus

namespace YMFlow.Lib.Torus

open scoped ENNReal
open YMFlow
variable {N : ℕ}

theorem shiftLinkMap_mem {x : Pt ℤ} {Y : Finset (Link ℤ)} {y : Link ℤ} (hy : y ∈ Y) :
    YMFlow.Lib.Misc.tl x y ∈ shiftLinks x Y := Finset.mem_image_of_mem _ hy

end YMFlow.Lib.Torus

namespace YMFlow.Lib.Torus

open YMFlow Matrix

theorem exp_int_period_Symbols (m : ℤ) (u : ℂ) (n : ℤ) :
    Complex.exp (Complex.I * (m : ℂ) * (u + 2 * Real.pi * (n : ℂ))) =
      Complex.exp (Complex.I * (m : ℂ) * u) := by
  have : Complex.I * (m : ℂ) * (u + 2 * Real.pi * (n : ℂ)) =
      Complex.I * (m : ℂ) * u + ((m * n : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

end YMFlow.Lib.Torus
