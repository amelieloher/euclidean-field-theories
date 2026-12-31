module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Data.Int.Lemmas
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import YMFlow.M1.Statements.Basics
public import YMFlow.M1.Statements.Compare
public import YMFlow.M1.Statements.Covariance
public import YMFlow.M1.Statements.Energy
public import YMFlow.M1.Statements.Facts
public import YMFlow.M1.Statements.Laws
public import YMFlow.M1.Statements.OneStep
public import YMFlow.Lib.Graphs.Graphs01
public import YMFlow.Lib.Haar.Haar01
public import YMFlow.Lib.Misc.Misc01
public import YMFlow.Lib.Misc.Misc03

/-!
# YMFlow.Lib.Graphs.Graphs03

Library subject `Graphs`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M1.Proofs.Interpolation.Field`
- `YMFlow.M1.Proofs.TreeGauge.Lists`
- `YMFlow.M2.Proofs.TaylorRules.Lists`
- `YMFlow.M1.Proofs.Byparts.Tree`
- `YMFlow.M1.Proofs.Interpolation.Tree`
- `YMFlow.M1.Proofs.Byparts.Weight`
- `YMFlow.M1.Proofs.Kcompare.Event`
- `YMFlow.M1.Proofs.Lift.Step`
- `YMFlow.M1.Proofs.Byparts.SliceAux`
- `YMFlow.M1.Proofs.Byparts.SliceHaar`
- `YMFlow.M1.Proofs.Byparts.SliceMain`
- `YMFlow.M1.Proofs.CondLaw.TreeMeas`
- `YMFlow.M1.Proofs.Tail.Final`
- `YMFlow.M1.Proofs.CondLaw.TreeKey`
- `YMFlow.M1.Proofs.Byparts.Far`
- `YMFlow.M1.Proofs.Cubes.Glue`
- `YMFlow.M1.Proofs.Fluctuation.TorJ`
- `YMFlow.M1.Proofs.Cycles`
- `YMFlow.M1.Proofs.Data.Count`
- `YMFlow.M1.Proofs.Legendre.Box`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Graphs

open YMFlow MeasureTheory ProbabilityTheory
variable {N : ℕ} {ε : ℝ}

theorem ae_coord_zero {L : ℕ+} (Γ : Link (Torus L) → Link (Torus L) → ℝ)
    (hS : (covMatT (N := N) Γ).PosSemidef) (e : Link (Torus L)) (hΓ : Γ e e = 0) (a : LieIdx N) :
    ∀ᵐ x ∂(multivariateGaussian 0 (covMatT (N := N) Γ)), x (e, a) = 0 := by
  have hmp := measurePreserving_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ _))
    (i := (e, a)) hS
  have hv : ((covMatT (N := N) Γ) (e, a) (e, a)).toNNReal = 0 := by
    simp [covMatT, hΓ]
  rw [hv, gaussianReal_zero_var] at hmp
  have h1 := hmp.measure_preimage (s := {(0 : ℝ)}ᶜ)
    (MeasurableSet.compl (measurableSet_singleton _)).nullMeasurableSet
  simp only [PiLp.zero_apply, Measure.dirac_apply' _ (MeasurableSet.compl (measurableSet_singleton _))] at h1
  have h2 : ({0}ᶜ : Set ℝ).indicator (1 : ℝ → ENNReal) 0 = 0 := by simp
  rw [h2] at h1
  rw [ae_iff]
  exact h1

theorem ae_tree_zero {L : ℕ+} (b : ℕ) (Γ : Link (Torus L) → Link (Torus L) → ℝ)
    (hS : (covMatT (N := N) Γ).PosSemidef) (hΓ : ∀ e, inTreeT b e → Γ e e = 0) :
    ∀ᵐ x ∂(multivariateGaussian 0 (covMatT (N := N) Γ)),
      ∀ e, inTreeT b e → Tcl N L x e = 0 := by
  rw [ae_all_iff]
  intro e
  by_cases he : inTreeT b e
  · have := (ae_all_iff (ι := LieIdx N)).2 (ae_coord_zero Γ hS e (hΓ e he))
    filter_upwards [this] with x hx _
    simp [Tcl_apply, fieldOfCoord, hx]
  · exact ae_of_all _ fun x h => absurd h he

end YMFlow.Lib.Graphs

namespace YMFlow.Lib.Graphs

open YMFlow
variable {R : Type} [CommRing R]

/-- The offset of the point reached after the first `k` coordinates. -/
def offPt (z : Pt ℤ) (k : ℕ) : Pt ℤ := fun a => if (a : ℕ) < k then z a else 0

/-- `w` lies in the box between `0` and `Z`, coordinatewise. -/
def Box (Z w : Pt ℤ) : Prop := ∀ a, min 0 (Z a) ≤ w a ∧ w a ≤ max 0 (Z a)

end YMFlow.Lib.Graphs

namespace YMFlow.Lib.Graphs.Box

open YMFlow
variable {R : Type} [CommRing R]

theorem abs_le {Z w : Pt ℤ} (h : Box Z w) (a : Dir) : |w a| ≤ |Z a| := by
  obtain ⟨h1, h2⟩ := h a
  rw [abs_eq_max_neg, abs_eq_max_neg]
  omega

end YMFlow.Lib.Graphs.Box

namespace YMFlow.Lib.Graphs

open YMFlow Filter Topology
variable {N : ℕ}

/-- The splittings of a list into two complementary sub-lists. -/
def split {α : Type} : List α → List (List α × List α)
  | [] => [([], [])]
  | a :: l => (split l).map (fun pq => (a :: pq.1, pq.2)) ++ (split l).map (fun pq => (pq.1, a :: pq.2))

theorem perm_of_mem_split {α : Type} : ∀ (l : List α) {pq : List α × List α}, pq ∈ split l →
    (pq.1 ++ pq.2).Perm l
  | [], pq, h => by simp [split] at h; subst h; simp
  | a :: l, pq, h => by
    simp only [split, List.mem_append, List.mem_map] at h
    rcases h with ⟨pq', hm, rfl⟩ | ⟨pq', hm, rfl⟩
    · exact (perm_of_mem_split l hm).cons a
    · exact List.perm_middle.trans ((perm_of_mem_split l hm).cons a)

theorem hasDerivAt_list_sum {ι : Type} (L : List ι) (f : ι → ℝ → ℝ) (f' : ι → ℝ) {x : ℝ}
    (h : ∀ i ∈ L, HasDerivAt (f i) (f' i) x) :
    HasDerivAt (fun s => (L.map fun i => f i s).sum) (L.map f').sum x := by
  induction L with
  | nil => simpa using hasDerivAt_const x (0 : ℝ)
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (h a (by simp)).add (ih fun i hi => h i (by simp [hi]))

end YMFlow.Lib.Graphs

namespace YMFlow.Lib.Graphs

open MeasureTheory YMFlow
open scoped ENNReal
variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)} {c₁ : ℝ}
  {χ₀ : ℝ → ℝ} {D : ℝ}

theorem Xi_nonneg (U : F.Fine m) (V : F.Coarse m) : 0 ≤ F.Xi m hm1 U V :=
  integral_nonneg fun _ => (Real.exp_pos _).le

/-- The weight `w_V(U) = e^{-H_m(U)} Ξ(U, g(V)V)` of Statement 6.7(d). -/
def wV (S : EventSetting F m hm1 c₁ χ₀ D) (V : F.Coarse m) (U : F.Fine m) : ℝ :=
  Real.exp (-F.energyAt m hm1.prev U) * F.Xi m hm1 U (gaugeAct (S.g V) V)

/-- The measure `ν_V = w_V · treeHaar`. -/
def nuV (S : EventSetting F m hm1 c₁ χ₀ D) (V : F.Coarse m) : Measure (F.Fine m) :=
  (treeHaar (N := N) K.b (F.side m)).withDensity fun U => ENNReal.ofReal (wV S V U)

end YMFlow.Lib.Graphs

namespace YMFlow.Lib.Graphs

open MeasureTheory YMFlow
open scoped ENNReal
variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)} {c₁ : ℝ}
  {χ₀ : ℝ → ℝ} {D : ℝ}
variable (S : EventSetting F m hm1 c₁ χ₀ D)

theorem wV_nonneg (V : F.Coarse m) (U : F.Fine m) : 0 ≤ wV S V U :=
  mul_nonneg (Real.exp_pos _).le (Xi_nonneg _ _)

end YMFlow.Lib.Graphs

namespace YMFlow.Lib.Graphs

open YMFlow
variable {N : ℕ} {ε : ℝ} {b : ℕ} {L : ℕ+}

theorem zeroTree_apply_of_tree (A : Field (Torus L) (Lie N)) {e : Link (Torus L)}
    (he : inTreeT b e) : zeroTree b A e = 0 := by simp [zeroTree, he]

end YMFlow.Lib.Graphs

namespace YMFlow.Lib.Graphs

open MeasureTheory Metric YMFlow
open scoped ENNReal
variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)} {c₁ : ℝ}
  {χ₀ : ℝ → ℝ} {D : ℝ}

/-- `U_X = U₀[e' := exp X]`. -/
def UX (U₀ : F.Fine m) (e' : Link (Torus (F.side m))) (X : Lie N) : F.Fine m :=
  Function.update U₀ e' (expSU X)

/-- `A_X = A₀[e' := s⁻¹ X]`. -/
def AX (s : ℝ) (A₀ : Field (Torus (F.side m)) (Lie N)) (e' : Link (Torus (F.side m))) (X : Lie N) :
    Field (Torus (F.side m)) (Lie N) :=
  Function.update A₀ e' (s⁻¹ • X)

/-- The sum of `log υ` of `Y^s` on the slice: the term of `e'` and the others. -/
theorem sum_logJ (H : HaarChart N) {s : ℝ} (hs : s ≠ 0) (A₀ : Field (Torus (F.side m)) (Lie N))
    (e' : FreeT K.b (F.side m)) (X : Lie N) :
    ∑ e : FreeT K.b (F.side m), Real.log (H.J (s • AX (F := F) s A₀ e'.1 X e.1) / H.J 0) =
      Real.log (H.J X / H.J 0) +
        ∑ e ∈ Finset.univ.erase e', Real.log (H.J (s • A₀ e.1) / H.J 0) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e')]
  congr 1
  · simp [AX, smul_smul, mul_inv_cancel₀ hs]
  · refine Finset.sum_congr rfl fun e he => ?_
    have hne : e.1 ≠ e'.1 := fun h => (Finset.ne_of_mem_erase he) (Subtype.ext h)
    simp [AX, Function.update_of_ne hne]

end YMFlow.Lib.Graphs

namespace YMFlow.Lib.Graphs

open MeasureTheory YMFlow
open scoped ENNReal
variable {N : ℕ}

theorem measurable_treeGauge {L : ℕ+} (o : Pt (Torus L)) (R : ℕ) :
    Measurable (fun U : Field (Torus L) (SU N) => torusTreeGauge o R U) := by
  refine measurable_pi_lambda _ fun x => ?_
  by_cases h : InCube 0 R (fun i => (x i - o i).valMinAbs)
  · simp only [torusTreeGauge, h, if_true]
    exact measurable_pathProd _ _
  · simp only [torusTreeGauge, h, if_false]
    exact measurable_const

end YMFlow.Lib.Graphs

namespace YMFlow.Lib.Graphs

open YMFlow Matrix

/-- The zeros of `h(c k)` are countable. -/
theorem countable_hvec_zero (c : ℝ) (hc : c ≠ 0) :
    {k : Dir → ℝ | hvec (c • k) = 0}.Countable := by
  have hsub : {k : Dir → ℝ | hvec (c • k) = 0} ⊆
      Set.range (fun z : Dir → ℤ => fun i => 2 * Real.pi * (z i : ℝ) / c) := by
    intro k hk
    have hk' : ∀ i, ∃ n : ℤ, k i = 2 * Real.pi * (n : ℝ) / c := by
      intro i
      have h1 : Complex.exp (Complex.I * (((c • k) i : ℝ) : ℂ)) = 1 := by
        have := congrFun hk i
        simpa [hvec, sub_eq_zero] using this
      obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h1
      refine ⟨n, ?_⟩
      have h2 : (c * k i : ℝ) = 2 * Real.pi * n := by
        have h3 : Complex.I * ((c * k i : ℝ) : ℂ) = Complex.I * ((2 * Real.pi * n : ℝ) : ℂ) := by
          rw [show ((c * k i : ℝ) : ℂ) = (((c • k) i : ℝ) : ℂ) by simp, hn]
          push_cast; ring
        exact_mod_cast mul_left_cancel₀ Complex.I_ne_zero h3
      field_simp
      linarith
    choose z hz using hk'
    exact ⟨z, funext fun i => (hz i).symm⟩
  exact (Set.countable_range _).mono hsub

theorem ae_hvec_ne (c : ℝ) (hc : c ≠ 0) :
    ∀ᵐ k : Dir → ℝ ∂MeasureTheory.volume, hvec (c • k) ≠ 0 := by
  have := (countable_hvec_zero c hc).measure_zero (MeasureTheory.volume : MeasureTheory.Measure (Dir → ℝ))
  exact MeasureTheory.measure_eq_zero_iff_ae_notMem.1 this

end YMFlow.Lib.Graphs

namespace YMFlow.Lib.Graphs

open MeasureTheory Metric YMFlow
open scoped ENNReal
variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)} {c₁ : ℝ}
  {χ₀ : ℝ → ℝ} {D : ℝ} (S : EventSetting F m hm1 c₁ χ₀ D)

/-- `⟪∂_{e'} g(A_X), v⟫ = s ∂_v φ(X)` for `φ(X) = g(A_X)`. -/
theorem inner_coordGrad_AX {g : Field (Torus (F.side m)) (Lie N) → ℝ} (hg : ContDiff ℝ 1 g)
    {s : ℝ} (hs : s ≠ 0) (A₀ : Field (Torus (F.side m)) (Lie N)) (e' : Link (Torus (F.side m)))
    (X v : Lie N) :
    inner ℝ (coordGrad g (AX (F := F) s A₀ e' X) e') v =
      s * fderiv ℝ (fun X' => g (AX (F := F) s A₀ e' X')) X v := by
  rw [inner_coordGrad]
  set φ := fun X' => g (AX (F := F) s A₀ e' X')
  have hφd : DifferentiableAt ℝ φ X := by
    have hA : ContDiff ℝ 1 fun X' : Lie N => AX (F := F) s A₀ e' X' := by
      unfold AX
      refine contDiff_pi.2 fun f => ?_
      by_cases hf : f = e'
      · subst hf; simpa using (contDiff_id.const_smul s⁻¹ : ContDiff ℝ 1 fun X' : Lie N => s⁻¹ • X')
      · simpa [Function.update_of_ne hf] using (contDiff_const : ContDiff ℝ 1 fun _ : Lie N => A₀ f)
    exact ((hg.comp hA).differentiable one_ne_zero) X
  have heq : (fun Y : Lie N => g (AX (F := F) s A₀ e' X + atLink e' Y)) =
      fun Y => φ (X + s • Y) := by
    funext Y
    simp only [φ]
    congr 1
    funext f
    by_cases hf : f = e'
    · subst hf; simp [AX, atLink, smul_add, smul_smul, inv_mul_cancel₀ hs]
    · simp [AX, atLink, hf]
  rw [heq]
  have hl : HasFDerivAt (fun Y : Lie N => X + s • Y) (s • ContinuousLinearMap.id ℝ (Lie N)) 0 :=
    ((hasFDerivAt_id (0 : Lie N)).const_smul s).const_add X
  have hc := (by simpa using hφd.hasFDerivAt : HasFDerivAt φ (fderiv ℝ φ X) (X + s • (0 : Lie N)))
  rw [show (fun Y : Lie N => φ (X + s • Y)) = φ ∘ (fun Y => X + s • Y) from rfl,
    (hc.comp (0 : Lie N) hl).fderiv]
  simp [smul_eq_mul]

/-- The cut-off data of `radial_cutoff` at the scale `a`. -/
def CutData (χ₀ : ℝ → ℝ) (Cχ a : ℝ) : Prop :=
  ContDiff ℝ 1 (fun x : Lie N => χ₀ (‖x‖ / a)) ∧
    (∀ x : Lie N, 2 * a ≤ ‖x‖ → χ₀ (‖x‖ / a) = 0) ∧
    ∀ x v : Lie N, |fderiv ℝ (fun y : Lie N => χ₀ (‖y‖ / a)) x v| ≤ Cχ / a * ‖v‖ ∧
      (‖x‖ ≤ a → fderiv ℝ (fun y : Lie N => χ₀ (‖y‖ / a)) x = 0)

theorem contDiff_AX (s : ℝ) (A₀ : Field (Torus (F.side m)) (Lie N)) (e' : Link (Torus (F.side m))) :
    ContDiff ℝ 1 fun X : Lie N => AX (F := F) s A₀ e' X := by
  unfold AX
  refine contDiff_pi.2 fun f => ?_
  by_cases hf : f = e'
  · subst hf; simpa using (contDiff_id.const_smul s⁻¹ : ContDiff ℝ 1 fun X' : Lie N => s⁻¹ • X')
  · simpa [Function.update_of_ne hf] using (contDiff_const : ContDiff ℝ 1 fun _ : Lie N => A₀ f)

end YMFlow.Lib.Graphs

namespace YMFlow.Lib.Graphs

open MeasureTheory
open scoped ENNReal
variable {N : ℕ} {b : ℕ} {Lc Lf : ℕ+}

theorem continuous_segPos {L : ℕ+} (p : Pt (Torus L)) (i : Dir) :
    ∀ k, Continuous fun U : Field (Torus L) (SU N) => segPos U p i k
  | 0 => continuous_const
  | k + 1 => by
      simp only [segPos]
      exact (continuous_segPos p i k).mul (continuous_apply _)

theorem continuous_segNeg {L : ℕ+} (p : Pt (Torus L)) (i : Dir) :
    ∀ k, Continuous fun U : Field (Torus L) (SU N) => segNeg U p i k
  | 0 => continuous_const
  | k + 1 => by
      simp only [segNeg]
      exact (continuous_segNeg p i k).mul (continuous_apply _).inv

theorem continuous_segProd {L : ℕ+} (p : Pt (Torus L)) (i : Dir) (t : ℤ) :
    Continuous fun U : Field (Torus L) (SU N) => segProd U p i t := by
  unfold segProd
  split_ifs
  · exact continuous_segPos _ _ _
  · exact continuous_segNeg _ _ _

theorem continuous_pathProd {L : ℕ+} (o : Pt (Torus L)) (z : Pt ℤ) :
    Continuous fun U : Field (Torus L) (SU N) => pathProd U o z := by
  unfold pathProd
  exact (((continuous_segProd _ _ _).mul (continuous_segProd _ _ _)).mul
    (continuous_segProd _ _ _)).mul (continuous_segProd _ _ _)

end YMFlow.Lib.Graphs

namespace YMFlow.Lib.Graphs

open MeasureTheory ProbabilityTheory
open scoped ENNReal
open YMFlow
variable {N : ℕ}

theorem card_pt (L : ℕ+) : (Fintype.card (Pt (Torus L)) : ℝ) = ((L : ℕ) : ℝ) ^ 4 := by
  simp [ZMod.card]

end YMFlow.Lib.Graphs

namespace YMFlow.Lib.Graphs

open MeasureTheory
open scoped ENNReal
variable {N : ℕ} {b : ℕ} {Lc Lf : ℕ+}

theorem measurable_treeExt : Measurable fun x : FreeT b Lf → SU N =>
    (fun e : Link (Torus Lf) => if h : inTreeT b e then (1 : SU N) else x ⟨e, h⟩) := by
  refine measurable_pi_lambda _ fun e => ?_
  by_cases hp : inTreeT b e
  · simp only [hp, dif_pos]
    exact measurable_const
  · simp only [hp, dif_neg, not_false_eq_true]
    exact measurable_pi_apply _

/-- The splitting of the links into the tree and the free links. -/
abbrev treeEquiv (b : ℕ) (L : ℕ+) (N : ℕ) : (Link (Torus L) → SU N) ≃ᵐ
    (Subtype (inTreeT b (L := L)) → SU N) × (FreeT b L → SU N) :=
  MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Link (Torus L) => SU N) (inTreeT b (L := L))

theorem treeEquiv_symm_apply (xt : Subtype (inTreeT b (L := Lf)) → SU N) (xf : FreeT b Lf → SU N)
    (e : Link (Torus Lf)) :
    (treeEquiv b Lf N).symm (xt, xf) e = if h : inTreeT b e then xt ⟨e, h⟩ else xf ⟨e, h⟩ := by
  simp [treeEquiv, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply]

end YMFlow.Lib.Graphs

namespace YMFlow.Lib.Graphs

open MeasureTheory Metric YMFlow Matrix
open scoped ENNReal

theorem norm_zeroTree_le {N : ℕ} {b : ℕ} {L : ℕ+} (A : Field (Torus L) (Lie N)) (e : Link (Torus L)) :
    ‖zeroTree b A e‖ ≤ ‖A e‖ := by
  unfold zeroTree; split_ifs <;> simp

end YMFlow.Lib.Graphs

namespace YMFlow.Lib.Graphs

open MeasureTheory
open scoped ENNReal
open YMFlow
variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

theorem card_cubeIdx (L R : ℕ) : Fintype.card (CubeIdx L R) = cubeCount L R ^ 4 := by
  simp [CubeIdx]

end YMFlow.Lib.Graphs

namespace YMFlow.Lib.Graphs

open scoped Matrix
open YMFlow
variable {p : BlockParams} {Lc Lf : ℕ+} (h : (Lf : ℕ) = p.b * Lc) {K : Kern}
  (hK : K.TransInv)

theorem jmapT_tree {e : Link (Torus Lf)} (he : inTreeT p.b e) (f : Link (Torus Lc)) :
    jmapT p Lc Lf K e f = 0 := by
  unfold jmapT
  exact Finset.sum_eq_zero fun e' _ => by simp [gammaT, he]

end YMFlow.Lib.Graphs

namespace YMFlow.Lib.Graphs

open MeasureTheory
open scoped ENNReal
variable {N : ℕ} {b : ℕ} {Lc Lf : ℕ+}

theorem lintegral_tree_split (Φ : Field (Torus Lf) (SU N) → ℝ≥0∞) (hΦ : Measurable Φ) :
    ∫⁻ a, Φ a ∂(haarField Lf) =
      ∫⁻ xt, ∫⁻ xf, Φ ((treeEquiv b Lf N).symm (xt, xf))
        ∂(Measure.pi fun _ : FreeT b Lf => haarSU N) ∂(Measure.pi fun _ : Subtype (inTreeT b (L := Lf)) => haarSU N) := by
  classical
  have hmp := measurePreserving_piEquivPiSubtypeProd (fun _ : Link (Torus Lf) => haarSU N)
    (inTreeT b (L := Lf))
  have hmz : Measurable fun z : (Subtype (inTreeT b (L := Lf)) → SU N) × (FreeT b Lf → SU N) =>
      Φ ((treeEquiv b Lf N).symm z) := hΦ.comp (treeEquiv b Lf N).symm.measurable
  have h1 := hmp.lintegral_comp_emb (treeEquiv b Lf N).measurableEmbedding
    (fun z => Φ ((treeEquiv b Lf N).symm z))
  simp only [MeasurableEquiv.symm_apply_apply] at h1
  rw [haarField, h1, lintegral_prod _ hmz.aemeasurable]

end YMFlow.Lib.Graphs

namespace YMFlow.Lib.Graphs

open YMFlow
variable {M : Type} [AddCommGroup M]

theorem basePl_inj (x : Pt ℤ) : Function.Injective (basePl x) := by
  rintro ⟨r, ⟨⟨i, j⟩, hij⟩⟩ ⟨r', ⟨⟨i', j'⟩, hij'⟩⟩ h
  simp only [basePl, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  simp only [Subtype.mk.injEq] at h2
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
  have hne : i ≠ j := hij.ne
  have h1' := sub_right_injective h1
  fin_cases r <;> fin_cases r' <;> simp at h1' ⊢
  all_goals first
    | exact absurd h1'.symm (YMFlow.Lib.Misc.unit_ne_zero _)
    | exact absurd h1' (YMFlow.Lib.Misc.unit_ne_zero _)
    | exact absurd h1' (unit_inj_of_ne hne)
    | exact absurd h1' (unit_inj_of_ne hne.symm)

theorem curlStar_eq [Module ℝ M] (F : Plaq ℤ → M) (e : Link ℤ) :
    curlStar F e = ∑ q : Fin 3 × {ij : Dir × Dir // ij.1 < ij.2},
      curl (unitField e) (basePl e.1 q) • F (basePl e.1 q) := by
  unfold curlStar plaqAround
  rw [Finset.singleton_biUnion]
  change ∑ p ∈ (Finset.univ.image (basePl e.1)).filter _, _ = _
  rw [Finset.sum_filter, Finset.sum_image (fun _ _ _ _ h => basePl_inj e.1 h)]
  refine Finset.sum_congr rfl fun q _ => ?_
  split_ifs with h
  · rfl
  · push Not at h
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    have h3 := h 3
    simp [Plaq.links] at h0 h1 h2 h3
    have : curl (unitField e) (basePl e.1 q) = 0 := by
      simp only [curl, unitField]
      rw [Pi.single_eq_of_ne h0, Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2, Pi.single_eq_of_ne h3]
      simp
    rw [this, zero_smul]

theorem curl_terms [Module ℝ M] (F : Plaq ℤ → M) (x : Pt ℤ) (k : Dir) (s : {ij : Dir × Dir // ij.1 < ij.2}) :
    ∑ r : Fin 3, curl (unitField (x, k)) (basePl x (r, s)) • F (basePl x (r, s)) =
      (if k = s.1.1 then F (x, s) - F (x - unit s.1.2, s) else 0) +
      (if k = s.1.2 then F (x - unit s.1.1, s) - F (x, s) else 0) := by
  obtain ⟨⟨i, j⟩, hij⟩ := s
  have hne : i ≠ j := hij.ne
  have e1 : x - unit i + unit j ≠ x := fun h => by
    rw [sub_add_eq_add_sub, sub_eq_iff_eq_add] at h
    exact unit_inj_of_ne hne.symm (add_left_cancel h)
  have e2 : x - unit j + unit i ≠ x := fun h => by
    rw [sub_add_eq_add_sub, sub_eq_iff_eq_add] at h
    exact unit_inj_of_ne hne (add_left_cancel h)
  simp only [Fin.sum_univ_three]
  simp [basePl, curl, unitField, Pi.single_apply, YMFlow.Lib.Misc.unit_ne_zero, sub_add_cancel, e1, e2]
  by_cases hk : k = i
  · subst hk
    simp [hne, hne.symm]
    module
  · by_cases hk' : k = j
    · subst hk'
      simp [hne, hne.symm]
      module
    · simp [Ne.symm hk, Ne.symm hk', hk, hk']

theorem curlStar_eq_dG [Module ℝ M] (F : Plaq ℤ → M) (e : Link ℤ) :
    curlStar F e = dG (altOf F) e.1 e.2 := by
  obtain ⟨x, k⟩ := e
  rw [curlStar_eq, Fintype.sum_prod_type_right]
  simp only [curl_terms]
  rw [Finset.sum_add_distrib, sum_pairs, sum_pairs]
  simp only [dG, altOf]
  fin_cases k <;> simp [Fin.sum_univ_four] <;> abel

theorem update_sub_unit_ne {s j : Dir} (h : j ≠ s) (x : Pt ℤ) (t : ℤ) :
    Function.update (x - unit j) s t = Function.update x s t - unit j := by
  funext m
  by_cases hm : m = s
  · subst hm; simp [YMFlow.Lib.Misc.unit_apply, Ne.symm h]
  · simp [Function.update_of_ne hm]

theorem update_sub_unit_self (s : Dir) (x : Pt ℤ) (t : ℤ) :
    Function.update (x - unit s) s t = Function.update x s t := by
  funext m
  by_cases hm : m = s
  · subst hm; simp
  · simp [YMFlow.Lib.Misc.unit_apply, hm]

theorem update_pred (s : Dir) (x : Pt ℤ) (t : ℤ) :
    Function.update x s (t - 1) = Function.update x s t - unit s := by
  funext m
  by_cases hm : m = s
  · subst hm; simp [YMFlow.Lib.Misc.unit_apply]
  · simp [YMFlow.Lib.Misc.unit_apply, hm]

theorem unit_nonneg (k m : Dir) : 0 ≤ (unit k : Pt ℤ) m := by
  rw [YMFlow.Lib.Misc.unit_apply]; split_ifs <;> omega

end YMFlow.Lib.Graphs

namespace YMFlow.Lib.Graphs

open YMFlow
variable {M : Type} [AddCommGroup M]
variable {A : Field ℤ M} {a b : Pt ℤ} {s k : Dir}

theorem gS_pred_lt (hA : ∀ x k, ¬ LIn a b x k → A (x, k) = 0) (x : Pt ℤ) (k : Dir)
    (h : a s < x s) : gS A a b s (x - unit s) k = A (x, k) + gS A a b s x k := by
  unfold gS
  have h1 : (x - unit s : Pt ℤ) s = x s - 1 := by simp [YMFlow.Lib.Misc.unit_apply]
  rw [if_pos (by rw [h1]; omega), if_pos h.le, h1]
  simp only [update_sub_unit_self]
  have := sum_Ioc_pred (fun t => A (Function.update x s t, k)) (x s) (b s) (fun hv => by
    simp only [Function.update_eq_self]
    refine hA x k fun hL => ?_
    have h2 := (hL s).2
    have h3 := unit_nonneg k s
    omega)
  simpa using this

theorem gS_pred_le (x : Pt ℤ) (k : Dir) (h : x s ≤ a s) : gS A a b s (x - unit s) k = 0 := by
  unfold gS
  have h1 : (x - unit s : Pt ℤ) s = x s - 1 := by simp [YMFlow.Lib.Misc.unit_apply]
  rw [if_neg (by rw [h1]; omega)]

theorem gS_diff {j : Dir} (hj : j ≠ s) (x : Pt ℤ) :
    gS A a b s x j - gS A a b s (x - unit j) j =
      if a s ≤ x s then ∑ t ∈ Finset.Ioc (x s) (b s),
        (A (Function.update x s t, j) - A (Function.update x s t - unit j, j)) else 0 := by
  unfold gS
  have h1 : (x - unit j : Pt ℤ) s = x s := by simp [YMFlow.Lib.Misc.unit_apply, hj.symm]
  simp only [h1, update_sub_unit_ne hj]
  split_ifs
  · rw [Finset.sum_sub_distrib]
  · simp

theorem dG_self_lt (x : Pt ℤ) (h : x s < a s) : dG (GS A a b s) x s = 0 := by
  rw [dG_self]
  exact Finset.sum_eq_zero fun j hj => by
    rw [gS_diff (Finset.ne_of_mem_erase hj), if_neg (by omega)]

theorem dG_self_ge (hA : ∀ x k, ¬ LIn a b x k → A (x, k) = 0)
    (hdiv : ∀ x, divergence A x = 0) (x : Pt ℤ) (h : a s ≤ x s) :
    dG (GS A a b s) x s = A (x, s) := by
  rw [dG_self]
  have e1 : ∀ j ∈ Finset.univ.erase s, (gS A a b s x j - gS A a b s (x - unit j) j) =
      ∑ t ∈ Finset.Ioc (x s) (b s),
        (A (Function.update x s t, j) - A (Function.update x s t - unit j, j)) := fun j hj => by
    rw [gS_diff (Finset.ne_of_mem_erase hj), if_pos h]
  rw [Finset.sum_congr rfl e1, Finset.sum_comm]
  have e2 : ∀ t ∈ Finset.Ioc (x s) (b s), ∑ j ∈ Finset.univ.erase s,
      (A (Function.update x s t, j) - A (Function.update x s t - unit j, j)) =
      A (Function.update x s (t - 1), s) - A (Function.update x s t, s) := fun t _ => by
    have hd := hdiv (Function.update x s t)
    unfold divergence at hd
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s), ← update_pred] at hd
    have : ∑ j ∈ Finset.univ.erase s, (A (Function.update x s t - unit j, j) -
        A (Function.update x s t, j)) =
        -∑ j ∈ Finset.univ.erase s, (A (Function.update x s t, j) -
          A (Function.update x s t - unit j, j)) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ => by abel
    rw [this] at hd
    rw [eq_sub_iff_add_eq, ← sub_eq_zero, ← neg_eq_zero]
    convert hd using 1
    abel
  rw [Finset.sum_congr rfl e2]
  have tele := sum_Ioc_tele (fun t => A (Function.update x s t, s)) (x s) (b s)
    (hA _ _ fun hL => by have := (hL s).2; simp [YMFlow.Lib.Misc.unit_apply] at this)
    (fun hb => by
      simp only [Function.update_eq_self]
      exact hA _ _ fun hL => by have := (hL s).2; simp [YMFlow.Lib.Misc.unit_apply] at this; omega)
  have e3 : ∑ t ∈ Finset.Ioc (x s) (b s),
      (A (Function.update x s (t - 1), s) - A (Function.update x s t, s)) =
      -∑ t ∈ Finset.Ioc (x s) (b s),
        (A (Function.update x s t, s) - A (Function.update x s (t - 1), s)) := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun t _ => by abel
  rw [e3, tele]
  simp

theorem LIn_update (hk : k ≠ s) {x : Pt ℤ} {t : ℤ} (hx : x s = a s)
    (h : LIn a b (Function.update x s t) k) : LIn a (Function.update b s (a s)) x k := by
  intro m
  have := h m
  by_cases hm : m = s
  · subst hm; simp [YMFlow.Lib.Misc.unit_apply, hk.symm, hx]
  · simpa [Function.update_of_ne hm] using this

theorem PIn_of_gS (hA : ∀ x k, ¬ LIn a b x k → A (x, k) = 0) {y : Pt ℤ} {i : Dir}
    (hg : gS A a b s y i ≠ 0) : PIn a b y s i ∧ PIn a b y i s := by
  unfold gS at hg
  by_cases h : a s ≤ y s
  swap
  · exact absurd (if_neg h) hg
  rw [if_pos h] at hg
  obtain ⟨t, ht, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hg
  rw [Finset.mem_Ioc] at ht
  have hL : LIn a b (Function.update y s t) i := by
    by_contra hc; exact hne (hA _ _ hc)
  constructor <;> intro m <;> have := hL m <;> by_cases hm : m = s
  all_goals first
    | (subst hm; simp [YMFlow.Lib.Misc.unit_apply] at this ⊢; omega)
    | (simp [YMFlow.Lib.Misc.unit_apply, hm] at this ⊢; omega)

theorem PIn_GS (hA : ∀ x k, ¬ LIn a b x k → A (x, k) = 0) {y : Pt ℤ} {i j : Dir}
    (h : GS A a b s y i j ≠ 0) : PIn a b y i j := by
  unfold GS at h
  by_cases h1 : i = s
  · subst h1
    by_cases h2 : j = i
    · simp [h2] at h
    · rw [if_pos rfl, if_neg h2] at h
      exact (PIn_of_gS hA h).1
  · by_cases h3 : j = s
    · subst h3
      rw [if_neg h1, if_pos rfl] at h
      exact (PIn_of_gS hA (fun hz => h (by simp [hz]))).2
    · simp [h1, h3] at h

theorem sweep_self (hA : ∀ x k, ¬ LIn a b x k → A (x, k) = 0)
    (hdiv : ∀ x, divergence A x = 0) (x : Pt ℤ) :
    A (x, s) - dG (GS A a b s) x s = 0 := by
  by_cases h : a s ≤ x s
  · rw [dG_self_ge hA hdiv x h, sub_self]
  · rw [dG_self_lt x (by omega), hA x s (fun hL => by have := (hL s).1; omega), sub_zero]

theorem sweep_ne (hA : ∀ x k, ¬ LIn a b x k → A (x, k) = 0) (hk : k ≠ s) (x : Pt ℤ)
    (hLb : ¬ LIn a (Function.update b s (a s)) x k) :
    A (x, k) - dG (GS A a b s) x k = 0 := by
  rcases lt_trichotomy (a s) (x s) with h | h | h
  · rw [dG_ne hk, gS_pred_lt hA x k h]; simp
  · have hz : ∀ t, A (Function.update x s t, k) = 0 := fun t =>
      hA _ _ (fun hL => hLb (LIn_update hk h.symm hL))
    have hx : A (x, k) = 0 := by simpa using hz (x s)
    rw [dG_ne hk, gS_pred_le x k h.ge, hx]
    unfold gS
    rw [if_pos h.le, Finset.sum_eq_zero (fun t _ => hz t)]
    simp
  · have hx : A (x, k) = 0 := hA x k (fun hL => by have := (hL s).1; omega)
    rw [dG_ne hk, gS_pred_le x k h.le, hx]
    unfold gS
    rw [if_neg (by omega)]
    simp

theorem cycles_core [Module ℝ M] (S : Finset Dir) : ∀ (a b : Pt ℤ) (A : Field ℤ M),
    (∀ i, a i ≤ b i) → (∀ i, i ∉ S → a i = b i) → (∀ x k, ¬ LIn a b x k → A (x, k) = 0) →
    (∀ x, divergence A x = 0) → ∃ G : Pt ℤ → Dir → Dir → M, Alt G ∧
      (∀ y i j, ¬ PIn a b y i j → G y i j = 0) ∧ ∀ x k, A (x, k) = dG G x k := by
  induction S using Finset.induction_on with
  | empty =>
    intro a b A _ hab hA _
    refine ⟨fun _ _ _ => 0, ⟨fun _ _ _ => by simp, fun _ _ => rfl⟩, fun _ _ _ _ => rfl,
      fun x k => ?_⟩
    rw [hA x k (fun hL => ?_)]
    · simp [dG]
    · have h1 := (hL k).1
      have h2 := (hL k).2
      have h3 := hab k (by simp)
      simp [YMFlow.Lib.Misc.unit_apply] at h2
      omega
  | insert s S hs ih =>
    intro a b A hle hab hA hdiv
    obtain ⟨G2, hG2a, hG2s, hG2⟩ := ih a (Function.update b s (a s))
      (fun e : Link ℤ => A e - dG (GS A a b s) e.1 e.2)
      (fun i => by
        by_cases hi : i = s
        · subst hi; simp
        · simpa [Function.update_of_ne hi] using hle i)
      (fun i hi => by
        by_cases his : i = s
        · subst his; simp
        · rw [Function.update_of_ne his]; exact hab i (by simp [his, hi]))
      (fun x k hL => by
        show A (x, k) - dG (GS A a b s) x k = 0
        by_cases hk : k = s
        · subst hk; exact sweep_self hA hdiv x
        · exact sweep_ne hA hk x hL)
      (fun x => by
        rw [divergence_sub (fun e : Link ℤ => A e) (fun e : Link ℤ => dG (GS A a b s) e.1 e.2) x,
          hdiv x, divergence_dG _ (alt_GS A a b s) x, sub_zero])
    refine ⟨fun y i j => GS A a b s y i j + G2 y i j, ⟨fun y i j => ?_, fun y i => ?_⟩,
      fun y i j hP => ?_, fun x k => ?_⟩
    · show GS A a b s y i j + G2 y i j = -(GS A a b s y j i + G2 y j i)
      rw [(alt_GS A a b s).1 y i j, hG2a.1 y i j, neg_add]
    · show GS A a b s y i i + G2 y i i = 0
      rw [(alt_GS A a b s).2 y i, hG2a.2 y i, add_zero]
    · show GS A a b s y i j + G2 y i j = 0
      rw [hG2s y i j (fun h => hP (PIn_mono (fun m => ?_) h)), add_zero]
      · by_contra hz; exact hP (PIn_GS hA hz)
      · by_cases hm : m = s
        · rw [hm]; simpa using hle s
        · simp [Function.update_of_ne hm]
    · have h2 : A (x, k) - dG (GS A a b s) x k = dG G2 x k := hG2 x k
      rw [dG_add, ← h2]; abel

theorem cycles_for (M : Type) [AddCommGroup M] [Module ℝ M] : _root_.YMFlow.Cycles.For M := by
  intro a b hab inside A hA hdiv
  have hA' : ∀ x k, ¬ LIn a b x k → A (x, k) = 0 := fun x k hL =>
    hA (x, k) fun ⟨h1, h2⟩ => hL fun m => ⟨(h1 m).1, by
      have := (h2 m).2
      simpa [Link.tgt] using this⟩
  obtain ⟨G, hGa, hGs, hG⟩ := cycles_core Finset.univ a b A hab
    (fun i hi => absurd (Finset.mem_univ i) hi) hA' (fun x => congrFun hdiv x)
  refine ⟨fun p => G p.1 p.2.1.1 p.2.1.2, fun p hp => ?_, ?_⟩
  · obtain ⟨y, ⟨⟨i, j⟩, hij⟩⟩ := p
    apply hGs
    intro hP
    apply hp
    intro k
    have hl : ∀ m, a m ≤ y m ∧ y m + (unit i : Pt ℤ) m + (unit j : Pt ℤ) m ≤ b m := hP
    have hab' := hab
    fin_cases k <;> refine ⟨fun m => ?_, fun m => ?_⟩ <;>
      · have h1 := hl m
        have h2 := unit_nonneg i m
        have h3 := unit_nonneg j m
        simp only [Plaq.links, Link.tgt, Pi.add_apply]
        simp
        omega
  · funext e
    obtain ⟨x, k⟩ := e
    rw [curlStar_eq_dG, altOf_eq hGa]
    exact hG x k

end YMFlow.Lib.Graphs

namespace YMFlow.Lib.Graphs

open YMFlow

theorem pdist_proj_add_le (L : ℕ+) (x : Pt (Torus L)) (y y' : Pt ℤ) :
    pdist (proj L y + x) (proj L y' + x) ≤ pdist y y' := by
  refine Finset.sup_le fun k _ => ?_
  have : (proj L y + x) k - (proj L y' + x) k = (((y k - y' k : ℤ)) : Torus L) := by
    simp [proj]
  rw [this]
  exact (YMFlow.Lib.Misc.cabs_torus_le L _).trans (Finset.le_sup (f := fun k => CoordAbs.cabs (y k - y' k))
    (Finset.mem_univ k))

end YMFlow.Lib.Graphs

namespace YMFlow.Lib.Graphs

open Filter Topology
open YMFlow

theorem card_boxN (n : ℕ) : (YMFlow.Lib.Misc.boxN n).card = n ^ 4 := by
  simp [YMFlow.Lib.Misc.boxN, Fintype.card_piFinset]

end YMFlow.Lib.Graphs
