module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Topology.MetricSpace.Contracting
public import YMFlow.M1.Statements.Basics
public import YMFlow.M1.Statements.Facts
public import YMFlow.M1.Statements.Gauss
public import YMFlow.M1.Statements.Laws
public import YMFlow.Paper.Defs.S11
public import YMFlow.Lib.Critical.Critical01
public import YMFlow.Lib.Critical.Critical02
public import YMFlow.Lib.Critical.Critical03
public import YMFlow.Lib.Critical.Critical05
public import YMFlow.Lib.Critical.Critical06
public import YMFlow.Lib.Graphs.Graphs06
public import YMFlow.Lib.Haar.Haar01
public import YMFlow.Lib.Misc.Misc01
public import YMFlow.Lib.Misc.Misc02
public import YMFlow.Lib.Misc.Misc09
public import YMFlow.Lib.Resolvent.Resolvent01
public import YMFlow.Lib.Resolvent.Resolvent03
public import YMFlow.Lib.Resolvent.Resolvent06
public import YMFlow.Lib.Taylor.Taylor02
public import YMFlow.Lib.Taylor.Taylor10
public import YMFlow.Lib.Torus.Torus01

/-!
# YMFlow.Lib.Critical.Critical07

Library subject `Critical`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M2.Proofs.CritField.Lat.Main`
- `YMFlow.M2.Proofs.CritField.Lat.Flat`
- `YMFlow.M2.Proofs.CritField.Inst.Z`
- `YMFlow.M2.Proofs.CritField.Inst.T`
- `YMFlow.M2.Proofs.LaplaceAsymp.CV.Fix`
- `YMFlow.M2.Proofs.LaplaceAsymp.Gauge.Inv`
- `YMFlow.M2.Proofs.Laplace.Est`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Critical

open scoped ENNReal Topology
open Filter
variable {N : ℕ} {ε : ℝ} {c₁ : ℝ} {R Rc : Type} [CommRing R] [CommRing Rc] [DecidableEq R] {c : ℝ} {Cj : ℕ → ℝ}
  {K : Construction N ε} {W : LocalTerms N c Cj} {h : SUFacts N c₁} {D : JetC K h}

/-- The gradient vanishes if and only if its values at the links do. -/
theorem grad_eq_zero_iff (L : Lat R Rc) {z : L.ZP N} (hz : z ∈ Metric.ball 0 D.ρ) :
    (∀ e, (latFam K W D.KJ D.CQ L).gradAt e z = 0) ↔ (latFam K W D.KJ D.CQ L).grad z = 0 := by
  have hT := latFam_good K W D L
  constructor
  · intro H
    ext1; funext e
    rw [hT.grad_apply hz, H]
    rfl
  · intro H e
    rw [← hT.grad_apply hz, H]
    rfl

end YMFlow.Lib.Critical

namespace YMFlow.Lib.Critical

open scoped ENNReal Topology
open Filter
variable {N : ℕ} {ε : ℝ} {c₁ : ℝ} {R Rc : Type} [CommRing R] [CommRing Rc] [DecidableEq R] {c : ℝ} {Cj : ℕ → ℝ}
  {K : Construction N ε} {W : LocalTerms N c Cj} {h : SUFacts N c₁} {D : JetC K h} {L : Lat R Rc}

/-- The derivatives at the flat field of a term which is `φ ∘ r` on the fields `A`. -/
theorem iter_jA {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] (t : (latFam K W D.KJ D.CQ L).J) {φ : P → ℝ}
    (r : FE L.Fr (Lie N) →L[ℝ] P) (hφ : ContDiffAt ℝ 3 φ 0)
    (he : ∀ A, (latFam K W D.KJ D.CQ L).τ t (jA N L A) = φ (r A)) {k : ℕ} (hk : k ≤ 3) (m : Fin k → FE L.Fr (Lie N)) :
    iteratedFDeriv ℝ k ((latFam K W D.KJ D.CQ L).τ t) 0 (fun i => jA N L (m i)) =
      iteratedFDeriv ℝ k φ 0 fun i => r (m i) := by
  have hT := latFam_good K W D L
  have h1 : ContDiffAt ℝ k ((latFam K W D.KJ D.CQ L).τ t) (jA N L 0) := by
    rw [map_zero]
    exact ((hT.smooth t).contDiffAt (Metric.isOpen_ball.mem_nhds (zero_mem D L))).of_le (by exact_mod_cast le_top)
  have h2 : ContDiffAt ℝ k φ (r 0) := by rw [map_zero]; exact hφ.of_le (by exact_mod_cast hk)
  have h3 := YMFlow.Lib.Taylor.iteratedFDeriv_comp_clm_at (jA N L) h1 le_rfl
  have h4 := YMFlow.Lib.Taylor.iteratedFDeriv_comp_clm_at r h2 le_rfl
  have h5 : (latFam K W D.KJ D.CQ L).τ t ∘ jA N L = φ ∘ r := funext he
  rw [h5, h4, map_zero, map_zero] at h3
  have := congrArg (fun F : ContinuousMultilinearMap ℝ (fun _ : Fin k => FE L.Fr (Lie N)) ℝ => F m) h3
  exact this.symm

theorem D2_eq_iter (t : (latFam K W D.KJ D.CQ L).J) (v w : L.ZP N) :
    (latFam K W D.KJ D.CQ L).D2 t 0 v w = iteratedFDeriv ℝ 2 ((latFam K W D.KJ D.CQ L).τ t) 0 ![v, w] := by
  have hT := latFam_good K W D L
  have hd : DifferentiableAt ℝ (fderiv ℝ ((latFam K W D.KJ D.CQ L).τ t)) 0 :=
    (((hT.smooth t).fderiv_of_isOpen Metric.isOpen_ball top_succ_le).contDiffAt
      (Metric.isOpen_ball.mem_nhds (zero_mem D L))).differentiableAt (by simp)
  rw [iteratedFDeriv_two_apply, LocalFam.D2, fderiv_clm_apply hd (differentiableAt_const _)]
  simp

/-- The second derivative at the flat field in two directions at links. -/
theorem D2_jA {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] (t : (latFam K W D.KJ D.CQ L).J) {φ : P → ℝ}
    (r : FE L.Fr (Lie N) →L[ℝ] P) (hφ : ContDiffAt ℝ 3 φ 0)
    (he : ∀ A, (latFam K W D.KJ D.CQ L).τ t (jA N L A) = φ (r A)) (e e' : L.Fr) (X Y : Lie N) :
    (latFam K W D.KJ D.CQ L).D2 t 0 (ιe (L.YP N) e' Y) (ιe (L.YP N) e X) =
      iteratedFDeriv ℝ 2 φ 0 ![r (lp.single ∞ e' Y), r (lp.single ∞ e X)] := by
  rw [D2_eq_iter]
  have h1 := iter_jA t r hφ he (k := 2) (by norm_num) ![lp.single ∞ e' Y, lp.single ∞ e X]
  have e1 : (fun i => jA N L ((![lp.single ∞ e' Y, lp.single ∞ e X] : Fin 2 → FE L.Fr (Lie N)) i)) =
      ![ιe (L.YP N) e' Y, ιe (L.YP N) e X] := by funext i; fin_cases i <;> rfl
  have e2 : (fun i => r ((![lp.single ∞ e' Y, lp.single ∞ e X] : Fin 2 → FE L.Fr (Lie N)) i)) =
      ![r (lp.single ∞ e' Y), r (lp.single ∞ e X)] := by funext i; fin_cases i <;> rfl
  rw [e1, e2] at h1
  exact h1

theorem fderiv_inl_zero (p : Pt R × Finset (Link ℤ)) (e : L.Fr) (X : Lie N) :
    fderiv ℝ ((latFam K W D.KJ D.CQ L).τ (.inl p)) 0 (ιe (L.YP N) e X) = 0 := by
  have h1 := iter_jA (D := D) (K := K) (W := W) (.inl p) (L.rdF (S := p.2) (L.rdW p.1)) (W_three p.2) (tau_inl_jA p) (k := 1)
    (by norm_num)
    fun _ => lp.single ∞ e X
  rw [iteratedFDeriv_one_apply] at h1
  exact h1.trans (derivX_one_zero p.2 _)

end YMFlow.Lib.Critical

namespace YMFlow.Lib.Critical

open scoped ENNReal Topology
open Filter
variable {N : ℕ} {ε : ℝ} {c₁ : ℝ} {c : ℝ} {Cj : ℕ → ℝ}
  {K : Construction N ε} {h : SUFacts N c₁}

/-- `Φ` on `ℤ⁴`. -/
theorem phiOf_Z (W0 : LocalAction N c Cj) (D : JetC K h) :
    (LZ K).PhiOf K W0.toLocalTerms D.KJ D.CQ D.ρ (PhiDiffZ K W0) := by
  intro z hz z' hz' h2 ⟨F, hF⟩
  have hs := (latFam_good K W0.toLocalTerms D (LZ K)).summable_diff hz hz' h2 hF
  refine Eq.trans ?_ (Summable.tsum_sum (hs.comp_injective Sum.inl_injective)
    (hs.comp_injective Sum.inr_injective)).symm
  unfold PhiDiffZ LocalTerms.diff
  congr 1
  refine tsum_congr fun f => ?_
  show _ = rho (expSU (z'.2.2 f) * _) - rho (expSU (z.2.2 f) * _)
  rw [h2]
  rfl

end YMFlow.Lib.Critical

namespace YMFlow.Lib.Critical

open scoped ENNReal Topology Matrix
open Filter
variable {N : ℕ} {ε : ℝ} {c₁ : ℝ} {c : ℝ} {Cj : ℕ → ℝ}
  {K : Construction N ε} {h : SUFacts N c₁} {Lc Lf : ℕ+}

theorem phiOf_T (W0 : LocalAction N c Cj) (D : JetC K h) (hL : (Lf : ℕ) = K.b * Lc) :
    (LT K Lc Lf hL).PhiOf K W0.toLocalTerms D.KJ D.CQ D.ρ (PsiT K W0 Lc Lf) := by
  intro z hz z' hz' h2 ⟨F, hF⟩
  have hs := (latFam_good K W0.toLocalTerms D (LT K Lc Lf hL)).summable_diff hz hz' h2 hF
  have hs1 := hs.comp_injective Sum.inl_injective
  refine Eq.trans ?_ (Summable.tsum_sum hs1 (hs.comp_injective Sum.inr_injective)).symm
  have e1 : ∑' p, (((latFam K W0.toLocalTerms D.KJ D.CQ (LT K Lc Lf hL)).τ (.inl p) z' -
      (latFam K W0.toLocalTerms D.KJ D.CQ (LT K Lc Lf hL)).τ (.inl p) z)) =
      W0.onTorus ((LT K Lc Lf hL).UZ z') - W0.onTorus ((LT K Lc Lf hL).UZ z) := by
    refine (Summable.tsum_prod' hs1 fun x => ?_).trans ?_
    · exact (summable_aX W0.toLocalTerms _).sub (summable_aX W0.toLocalTerms _)
    · rw [tsum_fintype]
      unfold LocalTerms.onTorus
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun x _ =>
        (summable_aX W0.toLocalTerms _).tsum_sub (summable_aX W0.toLocalTerms _)
  have e2 : ∑' f, (((latFam K W0.toLocalTerms D.KJ D.CQ (LT K Lc Lf hL)).τ (.inr f) z' -
      (latFam K W0.toLocalTerms D.KJ D.CQ (LT K Lc Lf hL)).τ (.inr f) z)) =
      ∑ f, rho (expSU (z.2.2 f) * (K.qLocal ((LT K Lc Lf hL).UZ z') f)⁻¹) -
        ∑ f, rho (expSU (z.2.2 f) * (K.qLocal ((LT K Lc Lf hL).UZ z) f)⁻¹) := by
    rw [tsum_fintype, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun f _ => ?_
    show rho (expSU (z'.2.2 f) * _) - rho (expSU (z.2.2 f) * _) = _
    rw [h2]
    rfl
  refine Eq.trans ?_ (congrArg₂ (· + ·) e1 e2).symm
  unfold PsiT torusPhi
  ring

end YMFlow.Lib.Critical

namespace YMFlow.Lib.Critical

open MeasureTheory Set
variable {N : ℕ} {ε : ℝ}

theorem treeGaugeT_eq (K : Construction N ε) {Lc : ℕ+} (U : Field (Torus (K.fineSide Lc)) (SU N)) :
    treeGaugeT K U = YMFlow.Lib.Graphs.gP (Lc := Lc) (b := K.b) rfl 1 U := by
  funext x
  simp [treeGaugeT, YMFlow.Lib.Graphs.gP, YMFlow.Lib.Taylor.ptree]

end YMFlow.Lib.Critical

namespace YMFlow.Lib.Critical

open MeasureTheory
variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

theorem treeGaugeT_coarse (K : Construction N ε) {Lc : ℕ+} (U : Field (Torus (K.fineSide Lc)) (SU N))
    (y : Pt (Torus Lc)) :
    treeGaugeT K U (coarsePt (rfl : ((K.fineSide Lc : ℕ+) : ℕ) = K.b * Lc) y) = 1 := by
  rw [treeGaugeT_eq, YMFlow.Lib.Critical.gP_coarsePt]
  rfl

theorem qLocal_treeFix (K : Construction N ε) (Lc : ℕ+) {ε' : ℝ} (hδ : 4 * ε' ≤ K.δ₀)
    (U : Field (Torus (K.fineSide Lc)) (SU N)) (hU : U ∈ regionV K Lc ε') (e : Link (Torus Lc)) :
    K.qLocal (treeFix K U) e = K.qLocal U e := by
  have hN : 0 < N := by have := K.two_le_N; omega
  have h : ((K.fineSide Lc : ℕ+) : ℕ) = K.b * Lc := rfl
  have hT : ∀ p, absSU (hol (treeFix K U) p) ≤ K.δ₀ := fun p =>
    (YMFlow.Lib.Resolvent.absSU_hol_le hN _ hU p).trans hδ
  have hUs : ∀ p, absSU (hol U p) ≤ K.δ₀ := by
    intro p
    have := hT p
    rwa [treeFix, YMFlow.Lib.Misc.hol_gaugeAct, YMFlow.Lib.Resolvent.absSU_conj] at this
  have fT : ∀ ω, K.Q h (treeFix K U) ω e = K.qLocal (treeFix K U) e := fun ω =>
    K.Q_flat h _ ω e fun p _ => hT p
  have fU : ∀ ω, K.Q h U ω e = K.qLocal U e := fun ω => K.Q_flat h _ ω e fun p _ => hUs p
  set ω : Ω Lc := fun _ => 0
  have key := YMFlow.Lib.Misc.Q_gauge_pointwise K h (treeGaugeT K U) U e (fun ω ω' => by rw [fU, fU])
    (fun ω ω' => by rw [← treeFix, fT, fT]) ω
  rw [← treeFix, fT, fU, treeGaugeT_coarse, treeGaugeT_coarse] at key
  simpa using key

end YMFlow.Lib.Critical

namespace YMFlow.Lib.Critical

open MeasureTheory Set
variable {N : ℕ} {ε : ℝ}

theorem continuous_treeFix (K : Construction N ε) (Lc : ℕ+) :
    Continuous (treeFix (N := N) K (Lc := Lc)) := by
  have : treeFix (N := N) K (Lc := Lc) =
      fun U => gaugeAct (YMFlow.Lib.Graphs.gP (Lc := Lc) (b := K.b) rfl 1 U) U := by
    funext U
    rw [treeFix, treeGaugeT_eq]
  rw [this]
  exact YMFlow.Lib.Graphs.continuous_tgauge rfl 1

end YMFlow.Lib.Critical

namespace YMFlow.Lib.Critical

open MeasureTheory Set
variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

/-- `𝒱_r` is measurable (it is closed). -/
theorem measurableSet_regionV (K : Construction N ε) (Lc : ℕ+) (r : ℝ) :
    MeasurableSet (regionV K Lc r) := by
  set R : Set (Field (Torus (K.fineSide Lc)) (SU N)) := {U | ∀ e, absSU (U e) ≤ r} with hR
  have hRc : IsClosed R := by
    have : R = ⋂ e, (fun U : Field (Torus (K.fineSide Lc)) (SU N) => absSU (U e)) ⁻¹' Iic r := by
      ext U; simp [hR]
    rw [this]
    exact isClosed_iInter fun e => isClosed_Iic.preimage (YMFlow.Lib.Misc.continuous_absSU.comp (continuous_apply e))
  have hreg : regionV K Lc r = treeFix K ⁻¹' R := rfl
  rw [hreg]
  exact (continuous_treeFix K Lc).measurable hRc.measurableSet

end YMFlow.Lib.Critical

namespace YMFlow.Lib.Critical

open MeasureTheory Set
variable {N : ℕ} {ε : ℝ}

theorem map_treeFix (K : Construction N ε) (Lc : ℕ+) :
    (haarField (K.fineSide Lc)).map (treeFix (N := N) K) = treeHaar K.b (K.fineSide Lc) := by
  have : treeFix (N := N) K (Lc := Lc) =
      fun U => gaugeAct (YMFlow.Lib.Graphs.gP (Lc := Lc) (b := K.b) rfl 1 U) U := by
    funext U
    rw [treeFix, treeGaugeT_eq]
  rw [this]
  exact YMFlow.Lib.Graphs.haar_map_tree YMFlow.Lib.Haar.Tree.map_mul_left_haar (YMFlow.Lib.Haar.map_mul_right_haar _) rfl 1

theorem integral_regionV_fix (K : Construction N ε) (Lc : ℕ+) {ε' : ℝ} (hε : 0 ≤ ε')
    (F : Field (Torus (K.fineSide Lc)) (SU N) → ℝ)
    (hF : ∀ U ∈ regionV K Lc ε', F (treeFix K U) = F U)
    (hm : AEStronglyMeasurable ({x : FreeT K.b (K.fineSide Lc) → SU N | ∀ f, absSU (x f) ≤ ε'}.indicator
      fun x => F (YMFlow.Lib.Resolvent.treeExt K.b (K.fineSide Lc) x)) (Measure.pi fun _ => haarSU N)) :
    ∫ U in regionV K Lc ε', F U ∂(haarField (K.fineSide Lc)) =
      ∫ x, {x : FreeT K.b (K.fineSide Lc) → SU N | ∀ f, absSU (x f) ≤ ε'}.indicator
        (fun x => F (YMFlow.Lib.Resolvent.treeExt K.b (K.fineSide Lc) x)) x ∂(Measure.pi fun _ => haarSU N) := by
  set R : Set (Field (Torus (K.fineSide Lc)) (SU N)) := {U | ∀ e, absSU (U e) ≤ ε'} with hR
  have hRc : IsClosed R := by
    have : R = ⋂ e, (fun U : Field (Torus (K.fineSide Lc)) (SU N) => absSU (U e)) ⁻¹' Iic ε' := by
      ext U; simp [hR]
    rw [this]
    exact isClosed_iInter fun e => isClosed_Iic.preimage (YMFlow.Lib.Misc.continuous_absSU.comp (continuous_apply e))
  have hreg : regionV K Lc ε' = treeFix K ⁻¹' R := rfl
  have hregm : MeasurableSet (regionV K Lc ε') := by
    rw [hreg]; exact (continuous_treeFix K Lc).measurable hRc.measurableSet
  have hpt : ∀ U, (regionV K Lc ε').indicator F U = R.indicator F (treeFix K U) := by
    intro U
    by_cases hU : U ∈ regionV K Lc ε'
    · rw [indicator_of_mem hU, indicator_of_mem (show treeFix K U ∈ R from hU), hF U hU]
    · rw [indicator_of_notMem hU, indicator_of_notMem (show treeFix K U ∉ R from hU)]
  have hext : ∀ x, R.indicator F (YMFlow.Lib.Resolvent.treeExt K.b (K.fineSide Lc) x) =
      {x : FreeT K.b (K.fineSide Lc) → SU N | ∀ f, absSU (x f) ≤ ε'}.indicator
        (fun x => F (YMFlow.Lib.Resolvent.treeExt K.b (K.fineSide Lc) x)) x := by
    intro x
    have hiff : YMFlow.Lib.Resolvent.treeExt K.b (K.fineSide Lc) x ∈ R ↔ ∀ f, absSU (x f) ≤ ε' := by
      constructor
      · intro h f
        have := h f.1
        simpa [YMFlow.Lib.Resolvent.treeExt, f.2] using this
      · intro h e
        by_cases he : inTreeT K.b e
        · simp only [YMFlow.Lib.Resolvent.treeExt, he, dif_pos]
          rw [absSU_one (by have := K.two_le_N; omega)]
          exact hε
        · simp only [YMFlow.Lib.Resolvent.treeExt, he, dif_neg, not_false_eq_true]
          exact h ⟨e, he⟩
    by_cases hx : ∀ f, absSU (x f) ≤ ε'
    · rw [indicator_of_mem (hiff.2 hx), indicator_of_mem (show x ∈ {x : FreeT K.b (K.fineSide Lc) → SU N |
        ∀ f, absSU (x f) ≤ ε'} from hx)]
    · rw [indicator_of_notMem (fun h => hx (hiff.1 h)), indicator_of_notMem (show x ∉ {x : FreeT K.b
        (K.fineSide Lc) → SU N | ∀ f, absSU (x f) ≤ ε'} from hx)]
  have hemb := measurableEmbedding_extT (N := N) K.b (K.fineSide Lc)
  have hmT : AEStronglyMeasurable (R.indicator F) (treeHaar K.b (K.fineSide Lc)) := by
    rw [treeHaar]
    refine hemb.aestronglyMeasurable_map_iff.2 ?_
    have : R.indicator F ∘ YMFlow.Lib.Resolvent.treeExt K.b (K.fineSide Lc) = {x : FreeT K.b (K.fineSide Lc) → SU N |
        ∀ f, absSU (x f) ≤ ε'}.indicator (fun x => F (YMFlow.Lib.Resolvent.treeExt K.b (K.fineSide Lc) x)) := funext hext
    rw [this]; exact hm
  rw [← integral_indicator hregm]
  simp_rw [hpt]
  rw [← integral_map (continuous_treeFix K Lc).aemeasurable (by rw [map_treeFix]; exact hmT),
    map_treeFix, treeHaar]
  have : (fun x : FreeT K.b (K.fineSide Lc) → SU N => fun e : Link (Torus (K.fineSide Lc)) =>
      if h : inTreeT K.b e then (1 : SU N) else x ⟨e, h⟩) = YMFlow.Lib.Resolvent.treeExt K.b (K.fineSide Lc) := rfl
  rw [this, hemb.integral_map]
  exact integral_congr_ae (Filter.Eventually.of_forall hext)

end YMFlow.Lib.Critical

namespace YMFlow.Lib.Critical

open MeasureTheory
variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

theorem onTorus_gaugeAct (W : LocalTerms N c Cj) {L : ℕ+} (g : Gauge (Torus L) N)
    (U : Field (Torus L) (SU N)) : W.onTorus (gaugeAct g U) = W.onTorus U := by
  unfold LocalTerms.onTorus
  refine Finset.sum_congr rfl fun x _ => tsum_congr fun X => ?_
  rw [YMFlow.Lib.Torus.periodic_gaugeAct, YMFlow.Lib.Misc.translate_gaugeAct, W.gauge X]

theorem torusPhi_treeFix (K : Construction N ε) (W0 : LocalAction N c Cj) (Lc : ℕ+) {ε' : ℝ}
    (hδ : 4 * ε' ≤ K.δ₀) (U : Field (Torus (K.fineSide Lc)) (SU N)) (hU : U ∈ regionV K Lc ε')
    (V : Field (Torus Lc) (SU N)) :
    torusPhi K W0 (treeFix K U) V = torusPhi K W0 U V := by
  unfold torusPhi
  congr 1
  · rw [treeFix, onTorus_gaugeAct]
  · exact Finset.sum_congr rfl fun f _ => by rw [qLocal_treeFix K Lc hδ U hU f]

theorem integrandI_treeFix (K : Construction N ε) {q : ℕ} (W : Fin (q + 1) → LocalAction N c Cj)
    (β : ℝ) (Lc : ℕ+) {ε' : ℝ} (hδ : 4 * ε' ≤ K.δ₀) (V : Field (Torus Lc) (SU N))
    (U : Field (Torus (K.fineSide Lc)) (SU N)) (hU : U ∈ regionV K Lc ε') :
    integrandI K W β V (treeFix K U) = integrandI K W β V U := by
  have hs : ∀ h : Fin (q + 1), (W h).onTorus (treeFix K U) = (W h).onTorus U := fun h => by
    rw [treeFix, onTorus_gaugeAct]
  unfold integrandI
  rw [torusPhi_treeFix K (W 0) Lc hδ U hU V]
  simp only [hs]

end YMFlow.Lib.Critical
