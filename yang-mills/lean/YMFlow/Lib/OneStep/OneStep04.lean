module

public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.SmoothSeries
public import YMFlow.M1.Statements.Compare
public import YMFlow.M1.Statements.Facts
public import YMFlow.M1.Statements.OneStep
public import YMFlow.Lib.Graphs.Graphs01
public import YMFlow.Lib.Graphs.Graphs05
public import YMFlow.Lib.Haar.Haar01
public import YMFlow.Lib.LatticeSym.LatticeSym01
public import YMFlow.Lib.Misc.Misc04
public import YMFlow.Lib.Misc.Misc09
public import YMFlow.Lib.OneStep.OneStep01

/-!
# YMFlow.Lib.OneStep.OneStep04

Library subject `OneStep`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M2.Proofs.LaplaceRadius.WPart`
- `YMFlow.M1.Proofs.Byparts.WeightHyp`
- `YMFlow.M1.Proofs.Data.Comp`
- `YMFlow.M1.Proofs.Normal.Cover`
- `YMFlow.M1.Proofs.Normal.WBasic`
- `YMFlow.M1.Proofs.Sbar.Fam`
- `YMFlow.M2.Proofs.LaplaceRadius.WSeries`
- `YMFlow.M1.Proofs.Data.Cover`
- `YMFlow.M1.Proofs.Normal.Avg`
- `YMFlow.M1.Proofs.Normal.WSmooth`
- `YMFlow.M1.Proofs.Sbar.Reduce2`
- `YMFlow.M1.Proofs.Data.Inst`
- `YMFlow.M1.Proofs.Hessian.AvgCut`
- `YMFlow.M1.Proofs.Normal.CoverSym`
- `YMFlow.M1.Proofs.Normal.WHess1`
- `YMFlow.M1.Proofs.Normal.WTerms`
- `YMFlow.M1.Proofs.Data.Bound`
- `YMFlow.M1.Proofs.Normal.WHess2`
- `YMFlow.M1.Proofs.Normal.WTorus`
- `YMFlow.M1.Proofs.Data.ESum`
- `YMFlow.M1.Proofs.Data.WSum`
- `YMFlow.M1.Proofs.Normal.Assemble`
- `YMFlow.M1.Proofs.Data.WInst`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.OneStep

variable {N : ℕ}

/-- The weights `C ‖a_X‖_{C³}` are summable over the pairs `(x, X)`. -/
theorem summable_pair_weight {c : ℝ} {Cj : ℕ → ℝ} (W : LocalTerms N c Cj) (L : ℕ+) (C : ℝ)
    (hC : 0 ≤ C) (m : ℕ) :
    Summable fun p : Pt (Torus L) × Finset (Link ℤ) =>
      C * ((cNorm (W.a p.2) p.2 3).toReal * (p.2.card : ℝ) ^ m) := by
  refine (summable_prod_of_nonneg fun p => ?_).2 ⟨fun x => ?_, Summable.of_finite⟩
  · exact mul_nonneg hC (mul_nonneg ENNReal.toReal_nonneg (by positivity))
  · exact (YMFlow.Lib.Graphs.summable_card_weight W m 3).mul_left C

theorem onTorus_eq_tsum {c : ℝ} {Cj : ℕ → ℝ} (W : LocalTerms N c Cj) {L : ℕ+}
    (A : Field (Torus L) (Lie N))
    (hs : Summable fun p : Pt (Torus L) × Finset (Link ℤ) => wterm W p A) :
    W.onTorus (expField A) = ∑' p : Pt (Torus L) × Finset (Link ℤ), wterm W p A := by
  rw [hs.tsum_prod, tsum_fintype]
  unfold LocalTerms.onTorus
  refine Finset.sum_congr rfl fun x _ => tsum_congr fun X => ?_
  exact a_translate_eq W x X A

end YMFlow.Lib.OneStep

namespace YMFlow.Lib.OneStep

open MeasureTheory Metric YMFlow
open scoped ENNReal
variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)} {c₁ : ℝ}
  {χ₀ : ℝ → ℝ} {D : ℝ} (S : EventSetting F m hm1 c₁ χ₀ D)

theorem hol_le {R : Type} [CommRing R] (hmul : ∀ V W : SU N, absSU (V * W) ≤ absSU V + absSU W)
    (hinv : ∀ V : SU N, absSU V⁻¹ = absSU V) (habs : ∀ A : Lie N, absSU (expSU A) ≤ ‖A‖)
    (W : Field R (Lie N)) {t : ℝ} (hW : ∀ f, ‖W f‖ ≤ t) (p : Plaq R) :
    absSU (hol (expField W) p) ≤ 4 * t := by
  have h1 : ∀ f, absSU (expField W f) ≤ t := fun f => (habs (W f)).trans (hW f)
  unfold hol
  calc absSU (expField W (p.1, p.2.1.1) * expField W (p.1 + unit p.2.1.1, p.2.1.2) *
        (expField W (p.1 + unit p.2.1.2, p.2.1.1))⁻¹ * (expField W (p.1, p.2.1.2))⁻¹)
      ≤ absSU (expField W (p.1, p.2.1.1) * expField W (p.1 + unit p.2.1.1, p.2.1.2) *
        (expField W (p.1 + unit p.2.1.2, p.2.1.1))⁻¹) + absSU (expField W (p.1, p.2.1.2))⁻¹ :=
        hmul _ _
    _ ≤ (absSU (expField W (p.1, p.2.1.1) * expField W (p.1 + unit p.2.1.1, p.2.1.2)) +
        absSU (expField W (p.1 + unit p.2.1.2, p.2.1.1))⁻¹) + absSU (expField W (p.1, p.2.1.2))⁻¹ := by
        gcongr; exact hmul _ _
    _ ≤ ((absSU (expField W (p.1, p.2.1.1)) + absSU (expField W (p.1 + unit p.2.1.1, p.2.1.2))) +
        absSU (expField W (p.1 + unit p.2.1.2, p.2.1.1))⁻¹) + absSU (expField W (p.1, p.2.1.2))⁻¹ := by
        gcongr; exact hmul _ _
    _ ≤ 4 * t := by
        rw [hinv, hinv]
        linarith [h1 (p.1, p.2.1.1), h1 (p.1 + unit p.2.1.1, p.2.1.2), h1 (p.1 + unit p.2.1.2, p.2.1.1),
          h1 (p.1, p.2.1.2)]

/-- The coarse links whose `Q` sees the fine link `e'`. -/
def NearSet (e' : Link (Torus (F.side m))) : Finset (Link (Torus (F.side (m + 1)))) :=
  Finset.univ.filter fun f => ldist e' (coarsePos (F.side_succ hm1) f) ≤ K.R₀ * K.b

theorem proj_coarseZ {b : ℕ} {Lc Lf : ℕ+} (h : (Lf : ℕ) = b * Lc) (y : Pt (Torus Lc)) :
    proj Lf (coarseZ b (liftPt y)) = coarsePt h y := by
  funext i
  simp [proj, coarseZ, liftPt, coarsePt]

theorem pdist_proj_add_le {L : ℕ+} (z : Pt ℤ) (y : Pt (Torus L)) :
    pdist (proj L z + y) y ≤ pdist z 0 := by
  unfold pdist
  refine Finset.sup_le fun i _ => ?_
  have : (proj L z + y) i - y i = ((z i : ℤ) : Torus L) := by simp [proj]
  rw [this]
  refine (YMFlow.Lib.Misc.cabs_le_natAbs _ (z i) rfl).trans ?_
  exact Finset.le_sup (f := fun i => CoordAbs.cabs (z i - (0 : Pt ℤ) i)) (Finset.mem_univ i)
    |>.trans' (by simp [CoordAbs.cabs])

end YMFlow.Lib.OneStep

namespace YMFlow.Lib.OneStep

open scoped ENNReal
open YMFlow
variable {N : ℕ}

/-- `a ↦ (a_{τ y})_{y ∈ Y}`. -/
def pullMap {R S : Type} (Y : Finset (Link S)) (T : Finset (Link R)) (τ : Link S → Link R)
    (hτ : ∀ y ∈ Y, τ y ∈ T) : (↥T → Lie N) →L[ℝ] (↥Y → Lie N) :=
  ContinuousLinearMap.pi fun y => ContinuousLinearMap.proj ⟨τ y.1, hτ y.1 y.2⟩

theorem norm_pullMap_le {R S : Type} (Y : Finset (Link S)) (T : Finset (Link R))
    (τ : Link S → Link R) (hτ : ∀ y ∈ Y, τ y ∈ T) : ‖(pullMap Y T τ hτ : (↥T → Lie N) →L[ℝ] _)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a => ?_
  rw [one_mul]
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun y => ?_
  exact norm_le_pi_norm a ⟨τ y.1, hτ y.1 y.2⟩

theorem chart_comp {R S : Type} [CommRing R] [DecidableEq R] [CommRing S] [DecidableEq S]
    (g : Field S (SU N) → ℝ) (Y : Finset (Link S)) (hY : DependsOn g (Y : Set (Link S)))
    (T : Finset (Link R)) (τ : Link S → Link R) (hτ : ∀ y ∈ Y, τ y ∈ T) (U : Field R (SU N)) :
    chart (fun V : Field R (SU N) => g (fun y => V (τ y))) T U =
      chart g Y (fun y => U (τ y)) ∘ (pullMap Y T τ hτ : (↥T → Lie N) →L[ℝ] _) := by
  classical
  funext a
  simp only [chart, Function.comp]
  apply hY
  intro y hy
  have hy' : y ∈ Y := hy
  simp only [expMul, extendZero, pullMap, dif_pos hy', dif_pos (hτ y hy'),
    ContinuousLinearMap.pi_apply, ContinuousLinearMap.proj_apply]

theorem dependsOn_comp {R S : Type} (g : Field S (SU N) → ℝ) (Y : Finset (Link S))
    (hY : DependsOn g (Y : Set (Link S))) (T : Finset (Link R)) (τ : Link S → Link R)
    (hτ : ∀ y ∈ Y, τ y ∈ T) :
    DependsOn (fun V : Field R (SU N) => g (fun y => V (τ y))) (T : Set (Link R)) := by
  intro V V' h
  apply hY
  intro y hy
  exact h _ (Finset.mem_coe.mpr (hτ y hy))

theorem contDiffAt_chart_comp {R S : Type} [CommRing R] [DecidableEq R] [CommRing S] [DecidableEq S]
    (g : Field S (SU N) → ℝ) (Y : Finset (Link S)) (hY : DependsOn g (Y : Set (Link S)))
    (T : Finset (Link R)) (τ : Link S → Link R) (hτ : ∀ y ∈ Y, τ y ∈ T) {n : WithTop ℕ∞}
    (hg : ∀ V : Field S (SU N), ContDiffAt ℝ n (chart g Y V) 0) (U : Field R (SU N)) :
    ContDiffAt ℝ n (chart (fun V : Field R (SU N) => g (fun y => V (τ y))) T U) 0 := by
  rw [chart_comp g Y hY T τ hτ U]
  have h0 : (pullMap Y T τ hτ : (↥T → Lie N) →L[ℝ] _) 0 = 0 := map_zero _
  have := hg (fun y => U (τ y))
  rw [← h0] at this
  exact ContDiffAt.comp 0 this (ContinuousLinearMap.contDiff _).contDiffAt

end YMFlow.Lib.OneStep

namespace YMFlow.Lib.OneStep

open YMFlow YMFlow.LocalTerms
open scoped ENNReal NNReal
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

/-- The summand `(x, X)` of `coverForm a l` at the links `es`. -/
def sm (a : Finset (Link ℤ) → Field ℤ (SU N) → ℝ) (l : ℕ) (es : Fin l → Link ℤ)
    (t : Pt ℤ × Finset (Link ℤ)) : ContinuousMultilinearMap ℝ (fun _ : Fin l => Lie N) ℝ :=
  derivForm (fun U => a t.2 (translate t.1 U)) (shiftLinks t.1 t.2) l es

theorem coverForm_eq (a : Finset (Link ℤ) → Field ℤ (SU N) → ℝ) (l : ℕ) (hl : 1 ≤ l)
    (es : Fin l → Link ℤ) : coverForm a l hl es = ∑' t, sm a l es t := rfl

theorem dependsOn_translate (v : Pt ℤ) {G : Field ℤ (SU N) → ℝ} {X : Finset (Link ℤ)}
    (hG : DependsOn G (X : Set (Link ℤ))) :
    DependsOn (fun V => G (translate v V)) (shiftLinks v X : Set (Link ℤ)) := by
  intro U U' h
  apply hG
  intro e he
  exact h (YMFlow.Lib.Misc.tl v e) (Finset.mem_coe.2 ((YMFlow.Lib.Misc.mem_shiftLinks v X e).2 he))

theorem shiftLinks_add (x v : Pt ℤ) (X : Finset (Link ℤ)) :
    shiftLinks (x + v) X = shiftLinks v (shiftLinks x X) := by
  ext e
  simp only [shiftLinks, Finset.mem_image]
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact ⟨(f.1 + x, f.2), ⟨f, hf, rfl⟩, by simp [add_assoc]⟩
  · rintro ⟨g, ⟨f, hf, rfl⟩, rfl⟩
    exact ⟨f, hf, by simp [add_assoc]⟩

end YMFlow.Lib.OneStep

namespace YMFlow.Lib.OneStep

open YMFlow
variable {N : ℕ}

/-- The four links of the plaquette with base point `0` and directions `ij`. -/
def pl (ij : {ij : Dir × Dir // ij.1 < ij.2}) : Finset (Link ℤ) :=
  Finset.univ.image (Plaq.links (((0 : Pt ℤ), ij) : Plaq ℤ))

/-- The plaquette term at the origin. -/
def pf (ij : {ij : Dir × Dir // ij.1 < ij.2}) : Field ℤ (SU N) → ℝ :=
  wilsonCoverTerm (((0 : Pt ℤ), ij) : Plaq ℤ)

theorem canon_eq (X : Finset (Link ℤ)) (U : Field ℤ (SU N)) :
    canonicalWilsonTerm X U = ∑ ij : {ij : Dir × Dir // ij.1 < ij.2}, if pl ij = X then pf ij U else 0 :=
  rfl

theorem dependsOn_wilsonCoverTerm (p : Plaq ℤ) :
    DependsOn (wilsonCoverTerm (N := N) p) (↑(Finset.univ.image p.links) : Set (Link ℤ)) := by
  intro U U' h
  have hk : ∀ k, U (p.links k) = U' (p.links k) := fun k =>
    h _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_univ k)))
  unfold wilsonCoverTerm hol
  have h0 := hk 0
  have h1 := hk 1
  have h2 := hk 2
  have h3 := hk 3
  simp only [Plaq.links, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 h3
  rw [h0, h1, h2, h3]

theorem gauge_wilsonCoverTerm (p : Plaq ℤ) : GaugeInv (wilsonCoverTerm (N := N) p) := by
  intro g U
  unfold wilsonCoverTerm hol gaugeAct
  simp only [Link.tgt]
  have e1 : p.1 + unit p.2.1.1 + unit p.2.1.2 = p.1 + unit p.2.1.2 + unit p.2.1.1 := by
    rw [add_assoc, add_assoc, add_comm (unit p.2.1.1)]
  rw [← YMFlow.Lib.Haar.rho_conj (g p.1)⁻¹ ]
  congr 1
  simp only [e1]
  group

end YMFlow.Lib.OneStep

namespace YMFlow.Lib.OneStep

open YMFlow
open scoped ENNReal NNReal
variable {N : ℕ} {L : ℕ+}

/-- `X` is retained (the definition of `Flow.Retained`, for the side `L` and the coefficient `α`). -/
def Ret (L : ℕ+) (α : ℝ) (X : Finset (Link (Torus L))) : Prop :=
  (sdiam X : ℝ) ≤ Real.log α ^ 5 ∧ 10 * sdiam X ≤ (L : ℕ)

instance  instDecidablePredFinsetLinkTorusRet (L : ℕ+) (α : ℝ) : DecidablePred (Ret L α) := fun X => by
  unfold Ret
  infer_instance

/-- The factor `(384 L⁴)⁻¹`. -/
def fac (L : ℕ+) : ℝ := ((Fintype.card PointSym : ℝ) * ((L : ℕ) : ℝ) ^ 4)⁻¹

theorem fac_nonneg : 0 ≤ fac L := by
  unfold fac
  positivity

theorem ofReal_fac_eq : ((‖fac L‖₊ : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (fac L) := by
  rw [ENNReal.ofReal_eq_coe_nnreal fac_nonneg]
  congr 1
  exact NNReal.eq (by simp [abs_of_nonneg fac_nonneg])

end YMFlow.Lib.OneStep

namespace YMFlow.Lib.OneStep

variable {N : ℕ}

/-- The uniform chart bound with `n = 3`, in the form used here. -/
def ChartBound (N : ℕ) (r C : ℝ) : Prop :=
  ∀ (R : Type) [CommRing R] [DecidableEq R] (Y : Finset (Link R)) (f : Field R (SU N) → ℝ),
    DependsOn f (Y : Set (Link R)) → IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) f Y →
    ∀ (V : Field R (SU N)) (M : ℝ), (∀ (V' : Field R (SU N)) (m : ℕ), m ≤ 3 →
      ‖derivX f Y V' m‖ ≤ M) →
    ∀ b : Y → Lie N, ‖b‖ < r → ContDiffAt ℝ (3 : ℕ) (chart f Y V) b ∧
      ∀ k ≤ 3, ‖iteratedFDeriv ℝ k (chart f Y V) b‖ ≤ C * M

end YMFlow.Lib.OneStep

namespace YMFlow.Lib.OneStep

variable {N : ℕ}
variable {r C : ℝ} (hch : ChartBound N r C) (hC : 0 ≤ C)
  {c : ℝ} {Cj : ℕ → ℝ} (W : LocalTerms N c Cj) (L : ℕ+)

theorem eval_tsum {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    (T : ι → ContinuousMultilinearMap ℝ (fun _ : Fin n => E) ℝ) (hT : Summable T)
    (v : Fin n → E) : (∑' i, T i) v = ∑' i, T i v :=
  (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => E) ℝ v).map_tsum hT

theorem tsum_gamma_le (D : Field (Torus L) (Lie N)) :
    ∑' p : Pt (Torus L) × Finset (Link ℤ), (cNorm (W.a p.2) p.2 3).toReal *
        ∑ f ∈ p.2, ‖D (projLink L (f.1 + liftPt p.1, f.2))‖ ^ 2 ≤
      (∑' X : Finset (Link ℤ), (cNorm (W.a X) X 3).toReal * X.card) * ∑ e, ‖D e‖ ^ 2 := by
  set S2 : ℝ := ∑ e, ‖D e‖ ^ 2 with hS2
  have hS2n : 0 ≤ S2 := Finset.sum_nonneg fun _ _ => by positivity
  set γ : Pt (Torus L) × Finset (Link ℤ) → ℝ := fun p => (cNorm (W.a p.2) p.2 3).toReal *
    ∑ f ∈ p.2, ‖D (projLink L (f.1 + liftPt p.1, f.2))‖ ^ 2 with hγ
  have hγn : ∀ p, 0 ≤ γ p := fun p =>
    mul_nonneg ENNReal.toReal_nonneg (Finset.sum_nonneg fun _ _ => by positivity)
  have hγle : ∀ p, γ p ≤ S2 * ((cNorm (W.a p.2) p.2 3).toReal * (p.2.card : ℝ) ^ 1) := by
    intro p
    have : ∑ f ∈ p.2, ‖D (projLink L (f.1 + liftPt p.1, f.2))‖ ^ 2 ≤ p.2.card * S2 := by
      have := Finset.sum_le_card_nsmul p.2 (fun f => ‖D (projLink L (f.1 + liftPt p.1, f.2))‖ ^ 2)
        S2 fun f _ => Finset.single_le_sum (f := fun e => ‖D e‖ ^ 2) (fun _ _ => by positivity)
          (Finset.mem_univ _)
      simpa using this
    simp only [hγ, pow_one]
    calc _ ≤ (cNorm (W.a p.2) p.2 3).toReal * (p.2.card * S2) :=
          mul_le_mul_of_nonneg_left this ENNReal.toReal_nonneg
      _ = _ := by ring
  have hγs : Summable γ := Summable.of_nonneg_of_le hγn hγle
    (summable_pair_weight W L S2 hS2n 1)
  have hfib : ∀ x : Pt (Torus L), Summable fun X : Finset (Link ℤ) => γ (x, X) := fun x =>
    Summable.of_nonneg_of_le (fun X => hγn (x, X)) (fun X => hγle (x, X))
      ((YMFlow.Lib.Graphs.summable_card_weight W 1 3).mul_left S2)
  rw [hγs.tsum_prod, tsum_fintype, ← Summable.tsum_finsetSum (fun x _ => hfib x),
    ← tsum_mul_right]
  refine Summable.tsum_le_tsum (fun X => ?_) (summable_sum fun x _ => hfib x)
    (((YMFlow.Lib.Graphs.summable_card_weight W 1 3).mul_right S2).congr fun X => by simp)
  simp only [hγ]
  rw [← Finset.mul_sum, Finset.sum_comm]
  calc (cNorm (W.a X) X 3).toReal *
        ∑ f ∈ X, ∑ x : Pt (Torus L), ‖D (projLink L (f.1 + liftPt x, f.2))‖ ^ 2
      ≤ (cNorm (W.a X) X 3).toReal * ∑ _f ∈ X, S2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun f _ =>
          sum_shift_le f (fun e => ‖D e‖ ^ 2) fun _ => by positivity) ENNReal.toReal_nonneg
    _ = (cNorm (W.a X) X 3).toReal * X.card * S2 := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring

theorem summable_gamma (D : Field (Torus L) (Lie N)) :
    Summable fun p : Pt (Torus L) × Finset (Link ℤ) => (cNorm (W.a p.2) p.2 3).toReal *
        ∑ f ∈ p.2, ‖D (projLink L (f.1 + liftPt p.1, f.2))‖ ^ 2 := by
  set S2 : ℝ := ∑ e, ‖D e‖ ^ 2 with hS2
  have hS2n : 0 ≤ S2 := Finset.sum_nonneg fun _ _ => by positivity
  refine Summable.of_nonneg_of_le (fun p => mul_nonneg ENNReal.toReal_nonneg
    (Finset.sum_nonneg fun _ _ => by positivity)) (fun p => ?_) (summable_pair_weight W L S2 hS2n 1)
  have : ∑ f ∈ p.2, ‖D (projLink L (f.1 + liftPt p.1, f.2))‖ ^ 2 ≤ p.2.card * S2 := by
    have := Finset.sum_le_card_nsmul p.2 (fun f => ‖D (projLink L (f.1 + liftPt p.1, f.2))‖ ^ 2)
      S2 fun f _ => Finset.single_le_sum (f := fun e => ‖D e‖ ^ 2) (fun _ _ => by positivity)
        (Finset.mem_univ _)
    simpa using this
  rw [pow_one]
  calc _ ≤ (cNorm (W.a p.2) p.2 3).toReal * (p.2.card * S2) :=
        mul_le_mul_of_nonneg_left this ENNReal.toReal_nonneg
    _ = _ := by ring

end YMFlow.Lib.OneStep

namespace YMFlow.Lib.OneStep

open scoped ENNReal
open YMFlow
variable {N : ℕ}

structure CoverTerms {R : Type} [CommRing R] [DecidableEq R] (d : Decomp R N) (κ s : ℝ)
    (G : d.ι → Field R (SU N) → ℝ) (T : d.ι → Finset (Link R)) : Prop where
  term : ∀ i A, d.term i A = termFn κ (G i) id s A
  supp : ∀ i, d.supp i = T i
  dep : ∀ i, DependsOn (G i) (T i : Set (Link R))
  smooth : ∀ i U, ContDiffAt ℝ ((6 : ℕ) : WithTop ℕ∞) (chart (G i) (T i) U) 0

end YMFlow.Lib.OneStep

namespace YMFlow.Lib.OneStep.CoverTerms

open scoped ENNReal
open YMFlow
variable {N : ℕ}
variable {R : Type} [CommRing R] [DecidableEq R] {d : Decomp R N} {κ s : ℝ}
  {G : d.ι → Field R (SU N) → ℝ} {T : d.ι → Finset (Link R)}

theorem term_eq (h : CoverTerms d κ s G T) (i : d.ι) :
    d.term i = termFn κ (G i) id s := funext (h.term i)

end YMFlow.Lib.OneStep.CoverTerms

namespace YMFlow.Lib.OneStep

open scoped ENNReal
open YMFlow
variable {N : ℕ}
variable {R : Type} [CommRing R] [DecidableEq R] {d : Decomp R N} {κ s : ℝ}
  {G : d.ι → Field R (SU N) → ℝ} {T : d.ι → Finset (Link R)}

theorem tsum_Dsum_ne_top {ι S : Type} [CommRing S] [DecidableEq S] (G : ι → Field S (SU N) → ℝ)
    (T : ι → Finset (Link S)) (j : ℕ) (hfin : ∀ l, l ≤ 6 → ∑' i, supDeriv (G i) (T i) l ≠ ⊤)
    (hj : j ≤ 6) : ∑' i, Dsum (G i) (T i) j ≠ ⊤ := by
  unfold Dsum
  rw [Summable.tsum_finsetSum fun l _ => ENNReal.summable]
  exact ENNReal.sum_ne_top.2 fun l hl => hfin l ((Finset.mem_Icc.1 hl).2.trans hj)

end YMFlow.Lib.OneStep

namespace YMFlow.Lib.OneStep

open YMFlow YMFlow.LocalTerms
open scoped ENNReal NNReal
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem lk_tl (σ : PointSym) (z : Pt ℤ) (g : Link ℤ) : YMFlow.Lib.LatticeSym.linkMap σ (YMFlow.Lib.Misc.tl z g) = YMFlow.Lib.Misc.tl (YMFlow.Lib.LatticeSym.ap σ z) (YMFlow.Lib.LatticeSym.linkMap σ g) := by
  obtain ⟨x, i⟩ := g
  simp only [YMFlow.Lib.Misc.tl, YMFlow.Lib.LatticeSym.lk_def, YMFlow.Lib.LatticeSym.ap_add]
  split_ifs <;> simp [add_sub_right_comm]

theorem imageSet_shift (σ : PointSym) (z : Pt ℤ) (X : Finset (Link ℤ)) :
    σ.imageSet (shiftLinks z X) = shiftLinks (YMFlow.Lib.LatticeSym.ap σ z) (σ.imageSet X) := by
  have h1 : ∀ w (Y : Finset (Link ℤ)), shiftLinks w Y = Y.image (YMFlow.Lib.Misc.tl w) := fun w Y => rfl
  rw [h1, h1, YMFlow.Lib.LatticeSym.imageSet_eq, YMFlow.Lib.LatticeSym.imageSet_eq, Finset.image_image, Finset.image_image]
  congr 1
  funext g
  exact lk_tl σ z g

/-- The reindexing of the pairs `(x, Y)`. -/
def Phi (σ : PointSym) : Pt ℤ × Finset (Link ℤ) ≃ Pt ℤ × Finset (Link ℤ) :=
  Equiv.prodCongr
    { toFun := YMFlow.Lib.LatticeSym.ap (inversePointSym σ), invFun := YMFlow.Lib.LatticeSym.ap σ, left_inv := YMFlow.Lib.LatticeSym.ap_inv_ap σ,
      right_inv := YMFlow.Lib.LatticeSym.ap_ap_inv σ }
    (YMFlow.Lib.LatticeSym.setEquiv (inversePointSym σ))

theorem derivX_comb {ι : Type} (s : Finset ι) (g : ι → Field ℤ (SU N) → ℝ) (r : ℝ)
    (Y : Finset (Link ℤ)) (U : Field ℤ (SU N)) (i : ℕ)
    (hg : ∀ σ ∈ s, ContDiffAt ℝ i (chart (g σ) Y U) 0) :
    derivX (fun V => r * ∑ σ ∈ s, g σ V) Y U i = r • ∑ σ ∈ s, derivX (g σ) Y U i := by
  have hc : chart (fun V => r * ∑ σ ∈ s, g σ V) Y U =
      fun a => r • ∑ σ ∈ s, chart (g σ) Y U a := by
    funext a
    simp [chart]
  have hsum : ContDiffAt ℝ i (fun a => ∑ σ ∈ s, chart (g σ) Y U a) 0 := ContDiffAt.sum hg
  unfold derivX
  rw [hc, iteratedFDeriv_const_smul_apply' hsum, iteratedFDeriv_fun_sum_apply hg]

end YMFlow.Lib.OneStep

namespace YMFlow.Lib.OneStep

open NormedSpace
open scoped Matrix.Norms.Frobenius
open YMFlow
variable {N : ℕ}

/-- The four links of a plaquette. -/
def linkOf (p : Plaq ℤ) : Finset (Link ℤ) := Finset.univ.image p.links

theorem links_mem (p : Plaq ℤ) (k : Fin 4) : p.links k ∈ linkOf p :=
  Finset.mem_image_of_mem _ (Finset.mem_univ k)

/-- The restriction of a field on the links of a plaquette to the four links in order. -/
def Tp (p : Plaq ℤ) : ((linkOf p) → Lie N) →L[ℝ] (Fin 4 → Lie N) :=
  LinearMap.mkContinuous
    { toFun := fun a k => a ⟨p.links k, links_mem p k⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } 1 (fun a => by
    rw [one_mul]
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun k => norm_le_pi_norm a _)

theorem Tp_apply (p : Plaq ℤ) (a : (linkOf p) → Lie N) (k : Fin 4) :
    Tp p a k = a ⟨p.links k, links_mem p k⟩ := rfl

theorem norm_Tp_le (p : Plaq ℤ) : ‖(Tp (N := N) p)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a => by
    rw [one_mul]
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun k => norm_le_pi_norm a _

end YMFlow.Lib.OneStep

namespace YMFlow.Lib.OneStep

open YMFlow
open scoped ENNReal NNReal
variable {N : ℕ} {L : ℕ+}

/-- The symmetry `(t, σ)` of the torus: `σ` followed by the translation by `t`. -/
def Th (L : ℕ+) (g : Pt (Torus L) × PointSym) : Sym (Torus L) := ⟨g.2.1, g.2.2, YMFlow.Lib.LatticeSym.ap g.2 g.1⟩

/-- The omitted sets. -/
def Om (L : ℕ+) (α : ℝ) : Finset (Finset (Link (Torus L))) :=
  Finset.univ.filter fun X => ¬ Ret L α X

end YMFlow.Lib.OneStep

namespace YMFlow.Lib.OneStep

open YMFlow
open scoped ENNReal NNReal
variable {N : ℕ} {L : ℕ+}
variable {c C : ℝ} {Cj : ℕ → ℝ} {α : ℝ} {H : Field (Torus L) (SU N) → ℝ}
  (d : AdmissibleData N c C Cj L α H)

/-- `(384 L⁴)⁻¹ Σ_{(t,σ)} Σ_{X omitted} E_X(U^{(t,σ)})`. -/
def Gfun (V : Field (Torus L) (SU N)) : ℝ :=
  fac L * ∑ q ∈ (Finset.univ : Finset (Pt (Torus L) × PointSym)) ×ˢ Om L α,
    d.E q.2 ((Th L q.1).pull V)

end YMFlow.Lib.OneStep

namespace YMFlow.Lib.OneStep

open scoped ENNReal
open YMFlow
variable {N : ℕ}

/-- The link map of the term `a_Y ∘ θ_x` on a torus. -/
def torusLinkMap (L : ℕ+) (x : Pt (Torus L)) (y : Link ℤ) : Link (Torus L) :=
  (proj L (y.1 + liftPt x), y.2)

theorem torusLinkMap_mem {L : ℕ+} (x : Pt (Torus L)) {Y : Finset (Link ℤ)} {y : Link ℤ}
    (hy : y ∈ Y) : torusLinkMap L x y ∈ torusImage x Y := by
  have hx : proj L (y.1 + liftPt x) = proj L y.1 + x := by
    funext k
    simp [proj, liftPt]
  have : torusLinkMap L x y = (proj L y.1 + x, y.2) := by simp [torusLinkMap, hx]
  rw [this]
  exact Finset.mem_image_of_mem _ hy

theorem torusTerm_eq {L : ℕ+} (g : Field ℤ (SU N) → ℝ) (x : Pt (Torus L)) :
    torusTerm g x = fun V : Field (Torus L) (SU N) => g (fun y => V (torusLinkMap L x y)) := rfl

theorem coverTerms_torus (L : ℕ+) (a : Finset (Link ℤ) → Field ℤ (SU N) → ℝ) (κ s : ℝ)
    (hdep : ∀ Y, DependsOn (a Y) (Y : Set (Link ℤ)))
    (hsm : ∀ Y V, ContDiffAt ℝ ((6 : ℕ) : WithTop ℕ∞) (chart (a Y) Y V) 0) :
    CoverTerms (torusDecompOf L a κ s) κ s (fun t => torusTerm (a t.2) t.1)
      (fun t => torusImage t.1 t.2) where
  term i A := rfl
  supp i := by
    classical
    show (if DependsOn (a i.2) (i.2 : Set (Link ℤ)) then torusImage i.1 i.2 else Finset.univ) = _
    rw [if_pos (hdep i.2)]
  dep i := torusTerm_dependsOn (hdep i.2) i.1
  smooth i U := by
    rw [torusTerm_eq]
    exact contDiffAt_chart_comp (a i.2) i.2 (hdep i.2) (torusImage i.1 i.2) (torusLinkMap L i.1)
      (fun _ hy => torusLinkMap_mem i.1 hy) (hsm i.2) U

end YMFlow.Lib.OneStep

namespace YMFlow.Lib.OneStep

open MeasureTheory
open scoped ENNReal
variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)}
  {c₁ : ℝ} {χ₀ : ℝ → ℝ} {D : ℝ} (S : EventSetting F m hm1 c₁ χ₀ D)

theorem chi_nonneg (hχ : CutoffSpec χ₀) (U : Field (Torus (F.side m)) (SU N))
    (V : Field (Torus (F.side (m + 1))) (SU N)) : 0 ≤ S.chi U V := by
  classical
  unfold EventSetting.chi
  exact Finset.prod_nonneg fun e _ => (hχ.2.1 _).1

theorem chi_le_one (hχ : CutoffSpec χ₀) (U : Field (Torus (F.side m)) (SU N))
    (V : Field (Torus (F.side (m + 1))) (SU N)) : S.chi U V ≤ 1 := by
  classical
  unfold EventSetting.chi
  exact Finset.prod_le_one (fun e _ => (hχ.2.1 _).1) fun e _ => (hχ.2.1 _).2

/-- `1 - χ ≤ 1_bad` on `𝒰`. -/
theorem one_sub_chi_le_bad (hχ : CutoffSpec χ₀) (hL : 0 < Real.log (F.βs m))
    (U : Field (Torus (F.side m)) (SU N)) (V : Field (Torus (F.side (m + 1))) (SU N))
    (hV : V ∈ S.𝒰) :
    ENNReal.ofReal (1 - S.chi U V) ≤ S.bad.indicator (fun _ => (1 : ℝ≥0∞)) (U, V) := by
  classical
  by_cases hb : (U, V) ∈ S.bad
  · rw [Set.indicator_of_mem hb]
    refine ENNReal.ofReal_le_one.2 ?_
    linarith [chi_nonneg S hχ U V]
  · rw [Set.indicator_of_notMem hb]
    have : S.chi U V = 1 := by
      unfold EventSetting.chi
      refine Finset.prod_eq_one fun e he => ?_
      have he' := (Finset.mem_filter.1 he).2
      have h1 : ‖S.Afld U V e‖ ≤ Real.log (F.βs m) ^ (2 * D + 7) := by
        by_contra hcon
        exact hb ⟨hV, e, he', not_le.1 hcon⟩
      have hp : 0 < Real.log (F.βs m) ^ (2 * D + 7) := Real.rpow_pos_of_pos hL _
      exact hχ.2.2.1 _ (div_nonneg (norm_nonneg _) hp.le) ((div_le_one hp).2 h1)
    rw [this]
    simp

end YMFlow.Lib.OneStep

namespace YMFlow.Lib.OneStep

open YMFlow YMFlow.LocalTerms
open scoped ENNReal NNReal
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

/-- `σ ↦ σ⁻¹` as an equivalence of the point symmetries. -/
def invEquiv : PointSym ≃ PointSym :=
  Function.Involutive.toPerm inversePointSym YMFlow.Lib.LatticeSym.inv_inv_PS

/-- `σ ↦ σ τ` (first `τ`, then `σ`) as an equivalence. -/
def mulEquiv (τ : PointSym) : PointSym ≃ PointSym where
  toFun σ := YMFlow.Lib.LatticeSym.mulPS σ τ
  invFun σ := YMFlow.Lib.LatticeSym.mulPS σ (inversePointSym τ)
  left_inv σ := by
    show YMFlow.Lib.LatticeSym.mulPS (YMFlow.Lib.LatticeSym.mulPS σ τ) (inversePointSym τ) = σ
    rw [YMFlow.Lib.LatticeSym.mulPS_assoc, YMFlow.Lib.LatticeSym.inv_mulPS, YMFlow.Lib.LatticeSym.mulPS_idPS]
  right_inv σ := by
    show YMFlow.Lib.LatticeSym.mulPS (YMFlow.Lib.LatticeSym.mulPS σ (inversePointSym τ)) τ = σ
    rw [YMFlow.Lib.LatticeSym.mulPS_assoc, YMFlow.Lib.LatticeSym.mulPS_inv, YMFlow.Lib.LatticeSym.mulPS_idPS]

theorem pull_form_eq {l : ℕ} (σ : PointSym) (F : Form N l) (es : Fin l → Link ℤ) :
    Form.pull σ F es = (∏ i, YMFlow.Lib.LatticeSym.sg σ (es i)) • F (fun i => YMFlow.Lib.LatticeSym.linkMap σ (es i)) := rfl

theorem pull_pull_form {l : ℕ} (τ σ : PointSym) (F : Form N l) :
    Form.pull τ (Form.pull σ F) = Form.pull (YMFlow.Lib.LatticeSym.mulPS σ τ) F := by
  funext es
  simp only [pull_form_eq, YMFlow.Lib.LatticeSym.lk_mul, YMFlow.Lib.LatticeSym.sg_mul, Finset.prod_mul_distrib, smul_smul]

/-- The average of the pulled forms. -/
def avgForm {l : ℕ} (F : Form N l) : Form N l :=
  (Fintype.card PointSym : ℝ)⁻¹ • ∑ σ : PointSym, Form.pull σ F

theorem avgForm_apply {l : ℕ} (F : Form N l) (es : Fin l → Link ℤ) :
    avgForm F es = (Fintype.card PointSym : ℝ)⁻¹ • ∑ σ : PointSym, Form.pull σ F es := by
  simp [avgForm]

theorem pull_avgForm {l : ℕ} (τ : PointSym) (F : Form N l) : Form.pull τ (avgForm F) = avgForm F := by
  funext es
  rw [pull_form_eq, avgForm_apply, avgForm_apply]
  have h : ∀ σ : PointSym, (∏ i, YMFlow.Lib.LatticeSym.sg τ (es i)) • Form.pull σ F (fun i => YMFlow.Lib.LatticeSym.linkMap τ (es i)) =
      Form.pull (YMFlow.Lib.LatticeSym.mulPS σ τ) F es := fun σ => by
    rw [← pull_pull_form]
    rfl
  rw [smul_comm, Finset.smul_sum]
  simp_rw [h]
  congr 1
  exact Fintype.sum_equiv (mulEquiv τ) _ _ (fun σ => rfl)

theorem avgForm_symInv {l : ℕ} (F : Form N l) : (avgForm F).SymInv := fun τ => pull_avgForm τ F

end YMFlow.Lib.OneStep

namespace YMFlow.Lib.OneStep

open NormedSpace
open scoped Matrix.Norms.Frobenius
open YMFlow
variable {N : ℕ}

/-- The combination `h₀ + h₁ - h₂ - h₃` of the four link variables of a plaquette. -/
def Sv (h : Fin 4 → Lie N) : Lie N := h 0 + h 1 + -h 2 + -h 3

end YMFlow.Lib.OneStep

namespace YMFlow.Lib.OneStep

open YMFlow
open scoped ENNReal NNReal
variable {N : ℕ}

theorem canon_eq_fam : (canonicalWilsonTerm : Finset (Link ℤ) → Field ℤ (SU N) → ℝ) =
    fam (fun ij : {ij : Dir × Dir // ij.1 < ij.2} => linkOf (((0 : Pt ℤ), ij) : Plaq ℤ))
      (fun ij => wilsonCoverTerm (((0 : Pt ℤ), ij) : Plaq ℤ)) := rfl

end YMFlow.Lib.OneStep

namespace YMFlow.Lib.OneStep

open scoped ENNReal
open YMFlow
variable {N : ℕ}

/-- The constant of the bound of the term `i`. -/
def Mconst (κ Cm : ℝ) (j : ℕ) : ℝ :=
  64 ^ j * |κ| * (((j + 1).factorial : ℝ) * (Cm * ((j + 1 : ℕ) : ℝ)) ^ (j + 1))

theorem Mconst_nonneg {κ Cm : ℝ} (hCm : 0 ≤ Cm) (j : ℕ) : 0 ≤ Mconst κ Cm j := by
  unfold Mconst; positivity

theorem card_le_mul {R : Type} {T : Finset (Link R)} (u : ℕ)
    (hcard : T.card ≤ 4 * (2 * u + 1) ^ 4) : (T.card : ℝ) ≤ 64 * (1 + (u : ℝ)) ^ 4 := by
  have h : (T.card : ℝ) ≤ 4 * (2 * (u : ℝ) + 1) ^ 4 := by exact_mod_cast hcard
  have h2 : (2 * (u : ℝ) + 1) ^ 4 ≤ (2 * (1 + (u : ℝ))) ^ 4 := by
    gcongr; linarith
  nlinarith [h2]

theorem weight_le {S : Type} [CommRing S] [DecidableEq S] {R : Type} {T : Finset (Link R)}
    (g : Field S (SU N) → ℝ) (Y : Finset (Link S)) (κ Cm s D : ℝ) (hCm : 0 ≤ Cm) (hs : 0 ≤ s)
    (j u : ℕ) (hcard : T.card ≤ 4 * (2 * u + 1) ^ 4) :
    (T.card : ℝ≥0∞) ^ j * (ENNReal.ofReal ((1 + (u : ℝ)) ^ D) *
      (ENNReal.ofReal (|κ| * (((j + 1).factorial : ℝ) * (Cm * (((j + 1 : ℕ) : ℝ) * 1) * s) ^ (j + 1))) *
        Dsum g Y (j + 1))) ≤
    ENNReal.ofReal (Mconst κ Cm j * (1 + (u : ℝ)) ^ (D + 4 * (j : ℝ)) * s ^ (j + 1)) *
      Dsum g Y (j + 1) := by
  have h1 : ((T.card : ℝ≥0∞)) ^ j = ENNReal.ofReal ((T.card : ℝ) ^ j) := by
    rw [ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  have hu : (0 : ℝ) ≤ 1 + (u : ℝ) := by positivity
  rw [h1, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
  have hc := card_le_mul u hcard
  have hc4 : (T.card : ℝ) ^ j ≤ 64 ^ j * (1 + (u : ℝ)) ^ (4 * j) := by
    calc (T.card : ℝ) ^ j ≤ (64 * (1 + (u : ℝ)) ^ 4) ^ j := by gcongr
      _ = _ := by rw [mul_pow, ← pow_mul]
  have hp : (1 + (u : ℝ)) ^ (D + 4 * (j : ℝ)) = (1 + (u : ℝ)) ^ D * (1 + (u : ℝ)) ^ (4 * j) := by
    rw [Real.rpow_add (by positivity), show (4 * (j : ℝ)) = ((4 * j : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast]
  rw [hp]
  have hX : 0 ≤ |κ| * (((j + 1).factorial : ℝ) * (Cm * (((j + 1 : ℕ) : ℝ) * 1) * s) ^ (j + 1)) := by
    positivity
  have e1 : |κ| * (((j + 1).factorial : ℝ) * (Cm * (((j + 1 : ℕ) : ℝ) * 1) * s) ^ (j + 1)) =
      (|κ| * (((j + 1).factorial : ℝ) * (Cm * ((j + 1 : ℕ) : ℝ)) ^ (j + 1))) * s ^ (j + 1) := by
    rw [mul_one, mul_pow]; ring
  rw [e1] at hX ⊢
  unfold Mconst
  have e2 : (64 : ℝ) ^ j * |κ| * (((j + 1).factorial : ℝ) * (Cm * ((j + 1 : ℕ) : ℝ)) ^ (j + 1)) *
      ((1 + (u : ℝ)) ^ D * (1 + (u : ℝ)) ^ (4 * j)) * s ^ (j + 1) =
      (64 ^ j * (1 + (u : ℝ)) ^ (4 * j)) * ((1 + (u : ℝ)) ^ D *
        ((|κ| * (((j + 1).factorial : ℝ) * (Cm * ((j + 1 : ℕ) : ℝ)) ^ (j + 1))) * s ^ (j + 1))) := by
    ring
  rw [e2]
  calc (T.card : ℝ) ^ j * (1 + (u : ℝ)) ^ D *
        ((|κ| * (((j + 1).factorial : ℝ) * (Cm * ((j + 1 : ℕ) : ℝ)) ^ (j + 1))) * s ^ (j + 1))
      = (T.card : ℝ) ^ j * ((1 + (u : ℝ)) ^ D *
        ((|κ| * (((j + 1).factorial : ℝ) * (Cm * ((j + 1 : ℕ) : ℝ)) ^ (j + 1))) * s ^ (j + 1))) := by ring
    _ ≤ _ := by gcongr

end YMFlow.Lib.OneStep

namespace YMFlow.Lib.OneStep

open NormedSpace
open scoped Matrix.Norms.Frobenius
open YMFlow
variable {N : ℕ}

theorem h2top : (2 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
  WithTop.coe_le_coe.2 (by exact_mod_cast le_top)

end YMFlow.Lib.OneStep

namespace YMFlow.Lib.OneStep

open YMFlow
variable {N : ℕ}

theorem tsum_canon (V : Field ℤ (SU N)) :
    ∑' X : Finset (Link ℤ), canonicalWilsonTerm X V =
      ∑ ij : {ij : Dir × Dir // ij.1 < ij.2}, wilsonCoverTerm (((0 : Pt ℤ), ij) : Plaq ℤ) V := by
  unfold canonicalWilsonTerm
  rw [Summable.tsum_finsetSum fun ij _ => summable_of_ne_finset_zero
    (s := {Finset.univ.image (Plaq.links (((0 : Pt ℤ), ij) : Plaq ℤ))}) fun X hX => by
      rw [if_neg]
      exact fun h => hX (by simp [h])]
  refine Finset.sum_congr rfl fun ij _ => ?_
  rw [tsum_eq_single (Finset.univ.image (Plaq.links (((0 : Pt ℤ), ij) : Plaq ℤ)))]
  · simp
  · intro X hX
    rw [if_neg (Ne.symm hX)]

end YMFlow.Lib.OneStep

namespace YMFlow.Lib.OneStep

open scoped ENNReal
open YMFlow
variable {N : ℕ}

theorem tsum_pt_prod {L : ℕ+} (g : Pt (Torus L) × Finset (Link ℤ) → ℝ≥0∞) :
    ∑' i, g i = ∑ x : Pt (Torus L), ∑' Y : Finset (Link ℤ), g (x, Y) := by
  rw [ENNReal.tsum_prod' , tsum_fintype]

theorem Dsum_le_mul {S : Type} [CommRing S] [DecidableEq S] (g : Field S (SU N) → ℝ)
    (Y : Finset (Link S)) (k : ℕ) (B : ℝ≥0∞) (h : ∀ l ∈ Finset.Icc 1 k, supDeriv g Y l ≤ B) :
    Dsum g Y k ≤ (k : ℝ≥0∞) * B := by
  unfold Dsum
  calc ∑ l ∈ Finset.Icc 1 k, supDeriv g Y l ≤ ∑ l ∈ Finset.Icc 1 k, B := Finset.sum_le_sum h
    _ = (k : ℝ≥0∞) * B := by simp [Finset.sum_const, Nat.card_Icc]

theorem supDeriv_le_cNorm {S : Type} [CommRing S] [DecidableEq S] (g : Field S (SU N) → ℝ)
    (Y : Finset (Link S)) {l k : ℕ} (h : l ≤ k) : supDeriv g Y l ≤ cNorm g Y k := by
  unfold cNorm
  exact le_iSup₂ (f := fun i (_ : i ∈ Finset.range (k + 1)) => supDeriv g Y i) l
    (Finset.mem_range.2 (Nat.lt_succ_of_le h))

theorem Mconst_abs (κ Cm : ℝ) (j : ℕ) : Mconst κ Cm j = |κ| * Mconst 1 Cm j := by
  unfold Mconst
  simp only [abs_one, mul_one]
  ring

/-- The sum over `Y`: `|Y|` and the polynomial are absorbed by `exp(c₀ d(Y))`. -/
theorem Ysum_le (a : Finset (Link ℤ) → Field ℤ (SU N) → ℝ) {c0 Cjk Mx p R' : ℝ} (k : ℕ)
    (hc0 : 0 < c0) (hMx : 0 ≤ Mx) (hp : 0 ≤ p) (hR : 0 ≤ R')
    (hsum : ∑' Y : Finset (Link ℤ), ENNReal.ofReal (Real.exp (c0 * dOrigin Y)) * cNorm (a Y) Y k ≤
      ENNReal.ofReal Cjk) :
    ∑' Y : Finset (Link ℤ), (if R' ≤ (sdiam Y : ℝ) then (Y.card : ℝ≥0∞) *
        (ENNReal.ofReal (Mx * (1 + (sdiam Y : ℝ)) ^ p) * cNorm (a Y) Y k) else 0) ≤
      ENNReal.ofReal (Mx * 64 * ((2 * (p + 4) / c0) ^ (p + 4) * Real.exp (c0 / 2)) *
        Real.exp (-(c0 * R') / 2) * Cjk) := by
  set K1 : ℝ := Mx * 64 * ((2 * (p + 4) / c0) ^ (p + 4) * Real.exp (c0 / 2)) *
        Real.exp (-(c0 * R') / 2) with hK1
  have hK1nn : 0 ≤ K1 := by positivity
  have h1 : ∀ Y : Finset (Link ℤ), (if R' ≤ (sdiam Y : ℝ) then (Y.card : ℝ≥0∞) *
        (ENNReal.ofReal (Mx * (1 + (sdiam Y : ℝ)) ^ p) * cNorm (a Y) Y k) else 0) ≤
      ENNReal.ofReal K1 * (ENNReal.ofReal (Real.exp (c0 * dOrigin Y)) * cNorm (a Y) Y k) := by
    intro Y
    by_cases hY : R' ≤ (sdiam Y : ℝ)
    · rw [if_pos hY, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_natCast, 
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul hK1nn]
      refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
      set u : ℝ := (sdiam Y : ℝ) with hu
      have hu0 : 0 ≤ u := by positivity
      have hc := card_le_mul (T := Y) (sdiam Y) (YMFlow.Lib.Graphs.card_le_sdiam_int Y)
      have hpl := poly_le (p := p + 4) (c := c0) (ℓ := 1) (R' := R') (u := u) (by linarith) hc0
        le_rfl hR hY
      simp only [Real.one_rpow, one_pow, mul_one, div_one] at hpl
      have hpow : (1 + u) ^ (p + 4) = (1 + u) ^ p * (1 + u) ^ 4 := by
        rw [Real.rpow_add (by positivity)]
        norm_num
      have hex : Real.exp (c0 * u) ≤ Real.exp (c0 * (dOrigin Y : ℝ)) := by
        apply Real.exp_le_exp.2
        exact mul_le_mul_of_nonneg_left (by rw [hu]; exact_mod_cast YMFlow.Lib.Graphs.dOrigin_ge_sdiam Y) hc0.le
      have hpos : 0 ≤ (1 + u) ^ p := by positivity
      calc (Y.card : ℝ) * (Mx * (1 + u) ^ p) ≤ (64 * (1 + u) ^ 4) * (Mx * (1 + u) ^ p) := by gcongr
        _ = Mx * 64 * ((1 + u) ^ p * (1 + u) ^ 4) := by ring
        _ = Mx * 64 * (1 + u) ^ (p + 4) := by rw [hpow]
        _ ≤ Mx * 64 * ((2 * (p + 4) / c0) ^ (p + 4) * Real.exp (c0 / 2) *
              (Real.exp (-(c0 * R') / 2) * Real.exp (c0 * u))) := by gcongr
        _ ≤ Mx * 64 * ((2 * (p + 4) / c0) ^ (p + 4) * Real.exp (c0 / 2) *
              (Real.exp (-(c0 * R') / 2) * Real.exp (c0 * (dOrigin Y : ℝ)))) := by gcongr
        _ = _ := by rw [hK1]; ring
    · rw [if_neg hY]; exact bot_le
  calc _ ≤ ∑' Y : Finset (Link ℤ), ENNReal.ofReal K1 *
        (ENNReal.ofReal (Real.exp (c0 * dOrigin Y)) * cNorm (a Y) Y k) := ENNReal.tsum_le_tsum h1
    _ = ENNReal.ofReal K1 * ∑' Y : Finset (Link ℤ),
        (ENNReal.ofReal (Real.exp (c0 * dOrigin Y)) * cNorm (a Y) Y k) := ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal K1 * ENNReal.ofReal Cjk := mul_le_mul' le_rfl hsum
    _ = _ := (ENNReal.ofReal_mul hK1nn).symm

end YMFlow.Lib.OneStep

namespace YMFlow.Lib.OneStep

open YMFlow YMFlow.LocalTerms
open scoped ENNReal NNReal
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem normalize_flat (W : LocalTerms N c Cj) (Y : Finset (Link ℤ)) :
    normalizeFamily W.a Y 1 = 0 := by
  simp [normalizeFamily, YMFlow.Lib.LatticeSym.pull_one']

end YMFlow.Lib.OneStep

namespace YMFlow.Lib.OneStep

open scoped ENNReal
open YMFlow
variable {N : ℕ}

theorem count_torus {L : ℕ+} (e₁ : Link (Torus L)) (Y : Finset (Link ℤ)) :
    ∑ x : Pt (Torus L), (if e₁ ∈ torusImage x Y then (1 : ℝ≥0∞) else 0) ≤ (Y.card : ℝ≥0∞) := by
  classical
  have h1 : ∀ x : Pt (Torus L), (if e₁ ∈ torusImage x Y then (1 : ℝ≥0∞) else 0) ≤
      ∑ y ∈ Y, if x = e₁.1 - proj L y.1 then 1 else 0 := by
    intro x
    by_cases hx : e₁ ∈ torusImage x Y
    · rw [if_pos hx]
      obtain ⟨y, hy, hxy⟩ := Finset.mem_image.1 hx
      have hxe : x = e₁.1 - proj L y.1 := by
        rw [← hxy]; simp
      calc (1 : ℝ≥0∞) = if x = e₁.1 - proj L y.1 then 1 else 0 := by rw [if_pos hxe]
        _ ≤ _ := Finset.single_le_sum (f := fun y => if x = e₁.1 - proj L y.1 then (1 : ℝ≥0∞) else 0)
          (fun _ _ => bot_le) hy
    · rw [if_neg hx]; exact bot_le
  calc _ ≤ ∑ x : Pt (Torus L), ∑ y ∈ Y, (if x = e₁.1 - proj L y.1 then (1 : ℝ≥0∞) else 0) :=
        Finset.sum_le_sum fun x _ => h1 x
    _ = ∑ y ∈ Y, ∑ x : Pt (Torus L), (if x = e₁.1 - proj L y.1 then (1 : ℝ≥0∞) else 0) :=
        Finset.sum_comm
    _ = (Y.card : ℝ≥0∞) := by simp

theorem count_shift (e₁ : Link ℤ) (Y : Finset (Link ℤ)) :
    ∑' x : Pt ℤ, (if e₁ ∈ shiftLinks x Y then (1 : ℝ≥0∞) else 0) ≤ (Y.card : ℝ≥0∞) := by
  classical
  have h1 : ∀ x : Pt ℤ, (if e₁ ∈ shiftLinks x Y then (1 : ℝ≥0∞) else 0) ≤
      ∑ y ∈ Y, if x = e₁.1 - y.1 then 1 else 0 := by
    intro x
    by_cases hx : e₁ ∈ shiftLinks x Y
    · rw [if_pos hx]
      obtain ⟨y, hy, hxy⟩ := Finset.mem_image.1 hx
      have hxe : x = e₁.1 - y.1 := by
        rw [← hxy]; simp
      calc (1 : ℝ≥0∞) = if x = e₁.1 - y.1 then 1 else 0 := by rw [if_pos hxe]
        _ ≤ _ := Finset.single_le_sum (f := fun y => if x = e₁.1 - y.1 then (1 : ℝ≥0∞) else 0)
          (fun _ _ => bot_le) hy
    · rw [if_neg hx]; exact bot_le
  calc _ ≤ ∑' x : Pt ℤ, ∑ y ∈ Y, (if x = e₁.1 - y.1 then (1 : ℝ≥0∞) else 0) :=
        ENNReal.tsum_le_tsum h1
    _ = ∑ y ∈ Y, ∑' x : Pt ℤ, (if x = e₁.1 - y.1 then (1 : ℝ≥0∞) else 0) :=
        Summable.tsum_finsetSum fun _ _ => ENNReal.summable
    _ = (Y.card : ℝ≥0∞) := by simp [tsum_ite_eq]

theorem swap_torus {L : ℕ+} (e₁ : Link (Torus L)) (Ψ : Finset (Link ℤ) → ℝ≥0∞) :
    ∑ x : Pt (Torus L), ∑' Y : Finset (Link ℤ), (if e₁ ∈ torusImage x Y then Ψ Y else 0) ≤
      ∑' Y : Finset (Link ℤ), (Y.card : ℝ≥0∞) * Ψ Y := by
  rw [← Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  refine ENNReal.tsum_le_tsum fun Y => ?_
  have : ∀ x : Pt (Torus L), (if e₁ ∈ torusImage x Y then Ψ Y else 0) =
      (if e₁ ∈ torusImage x Y then (1 : ℝ≥0∞) else 0) * Ψ Y := by
    intro x; split_ifs <;> simp
  simp only [this]
  rw [← Finset.sum_mul]
  exact mul_le_mul' (count_torus e₁ Y) le_rfl

theorem swap_shift (e₁ : Link ℤ) (Ψ : Finset (Link ℤ) → ℝ≥0∞) :
    ∑' x : Pt ℤ, ∑' Y : Finset (Link ℤ), (if e₁ ∈ shiftLinks x Y then Ψ Y else 0) ≤
      ∑' Y : Finset (Link ℤ), (Y.card : ℝ≥0∞) * Ψ Y := by
  rw [ENNReal.tsum_comm]
  refine ENNReal.tsum_le_tsum fun Y => ?_
  have : ∀ x : Pt ℤ, (if e₁ ∈ shiftLinks x Y then Ψ Y else 0) =
      (if e₁ ∈ shiftLinks x Y then (1 : ℝ≥0∞) else 0) * Ψ Y := by
    intro x; split_ifs <;> simp
  simp only [this]
  rw [ENNReal.tsum_mul_right]
  exact mul_le_mul' (count_shift e₁ Y) le_rfl

theorem contDiffAt_of_isCk {c : ℝ} {Cj : ℕ → ℝ} (W : LocalTerms N c Cj) (Y : Finset (Link ℤ))
    (V : Field ℤ (SU N)) (l : ℕ) : ContDiffAt ℝ (l : WithTop ℕ∞) (chart (W.a Y) Y V) 0 :=
  (W.smooth Y V).of_le (WithTop.coe_le_coe.2 le_top)

end YMFlow.Lib.OneStep
