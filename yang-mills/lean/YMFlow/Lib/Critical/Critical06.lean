module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Topology.MetricSpace.Contracting
public import YMFlow.M1.Statements.Basics
public import YMFlow.M1.Statements.Facts
public import YMFlow.M1.Statements.Gauss
public import YMFlow.M1.Statements.Laws
public import YMFlow.M2.Statements.OneLoop
public import YMFlow.Lib.Critical.Critical01
public import YMFlow.Lib.Critical.Critical02
public import YMFlow.Lib.Critical.Critical03
public import YMFlow.Lib.Critical.Critical05
public import YMFlow.Lib.LatticeSym.LatticeSym01
public import YMFlow.Lib.LatticeSym.LatticeSym03
public import YMFlow.Lib.Misc.Misc01
public import YMFlow.Lib.OneStep.OneStep01
public import YMFlow.Lib.Resolvent.Resolvent05
public import YMFlow.Lib.SUChart.SUChart01
public import YMFlow.Lib.SUChart.SUChart07
public import YMFlow.Lib.SUChart.SUChart09
public import YMFlow.Lib.SUChart.SUChart11
public import YMFlow.Lib.Series.Series01
public import YMFlow.Lib.Taylor.Taylor02
public import YMFlow.Lib.Taylor.Taylor10

/-!
# YMFlow.Lib.Critical.Critical06

Library subject `Critical`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M2.Proofs.CritField.Lat.Crit`
- `YMFlow.M2.Proofs.CritField.Lat.Main`
- `YMFlow.M2.Proofs.CritField.Lat.Coarse`
- `YMFlow.M2.Proofs.CritField.Lat.Flat`
- `YMFlow.M2.Proofs.CritField.Inst.Geo`
- `YMFlow.M2.Proofs.Laplace.Est`
- `YMFlow.M2.Proofs.CritField.Inst.T`
- `YMFlow.M2.Proofs.CritField.Inst.TMain`
- `YMFlow.M2.Proofs.CritField.Loc.QTerm`
- `YMFlow.M2.Proofs.CritField.Lat.Fam`
- `YMFlow.M2.Proofs.CritField.Lat.Good`
- `YMFlow.M2.Proofs.CritField.Lat.Fix`
- `YMFlow.M2.Proofs.CritField.Lat.Hess`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Critical

open scoped ENNReal Topology
open Filter
variable {N : ℕ} {ε : ℝ} {c₁ : ℝ} {R Rc : Type} [CommRing R] [CommRing Rc] [DecidableEq R] {c : ℝ} {Cj : ℕ → ℝ}
  {K : Construction N ε} {W : LocalTerms N c Cj}
variable {h : SUFacts N c₁} {L : Lat R Rc}

/-- The field at `z` moved at one link. -/
theorem UZ_move {z z' : L.ZP N} (e : L.Fr) (X X' : Lie N)
    (hne : ∀ e' : L.Fr, e' ≠ e → expSU (z.1 e') * expSU (z.2.1 e') = expSU (z'.1 e') * expSU (z'.2.1 e'))
    (he : expSU (z.1 e + X) * expSU (z.2.1 e) = expSU (z'.1 e + X') * expSU (z'.2.1 e)) :
    L.UZ (z + ιe (L.YP N) e X) = L.UZ (z' + ιe (L.YP N) e X') := by
  have key : ∀ (y : L.ZP N) (Y : Lie N) (e' : L.Fr), L.UZ (y + ιe (L.YP N) e Y) e'.1 =
      expSU (y.1 e' + if e' = e then Y else 0) * expSU (y.2.1 e') := fun y Y e' => by
    rw [L.UZ_free, Prod.snd_add, Prod.fst_add, ιe_apply, add_zero, lp.coeFn_add, Pi.add_apply]
    congr 3
    split_ifs with h'
    · subst h'; exact lp.single_apply_self (E := fun _ : L.Fr => Lie N) ∞ e' Y
    · exact lp.single_apply_ne (E := fun _ : L.Fr => Lie N) ∞ e Y h'
  funext g
  by_cases hg : L.tree g
  · rw [L.UZ_tree _ hg, L.UZ_tree _ hg]
  · rw [key z X ⟨g, hg⟩, key z' X' ⟨g, hg⟩]
    by_cases h' : (⟨g, hg⟩ : L.Fr) = e
    · rw [if_pos h', if_pos h', h', he]
    · rw [if_neg h', if_neg h', add_zero, add_zero, hne _ h']

end YMFlow.Lib.Critical

namespace YMFlow.Lib.Critical

open scoped ENNReal Topology
open Filter
variable {N : ℕ} {ε : ℝ} {c₁ : ℝ} {R Rc : Type} [CommRing R] [CommRing Rc] [DecidableEq R] {c : ℝ} {Cj : ℕ → ℝ}
  {K : Construction N ε} {W : LocalTerms N c Cj} {h : SUFacts N c₁}

omit [DecidableEq R] in
/-- The field `exp(a)` at a free link. -/
theorem UZ_zero_free (L : Lat R Rc) (a : FE L.Fr (Lie N)) (B : lp (fun _ : Link Rc => Lie N) ∞) (e : L.Fr) :
    L.UZ (0, (a, B)) e.1 = expSU (a e) := by
  have h1 := L.UZ_free ((0, (a, B)) : L.ZP N) e
  have h2 : ((0, (a, B)) : L.ZP N).1 e = 0 := rfl
  rw [h2, YMFlow.Lib.SUChart.expSU_zero', one_mul] at h1
  exact h1

end YMFlow.Lib.Critical

namespace YMFlow.Lib.Critical

open scoped ENNReal Topology
open Filter
attribute [local instance] Matrix.frobeniusNormedRing Matrix.frobeniusNormedAlgebra
variable {N : ℕ} {c₁ : ℝ}

/-- The logarithm of `exp(B)V₀` depends smoothly, as a bounded field, on the parameters of a finite slice. -/
theorem slice_smooth {Rc : Type} [DecidableEq Rc] (h : SUFacts N c₁) {V₀ : Field Rc (SU N)} {r : ℝ} (hr1 : r < c₁)
    (hV : ∀ f, absSU (V₀ f) < r) {k : ℕ} (es : Fin k → Link Rc) (Xs : Fin k → Lie N) :
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun t : Fin k → ℝ => logC (expMul (∑ i, t i • atLink (es i) (Xs i)) V₀)) 0 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine (contDiffAt_const (c := logC (expMul (∑ i, (0 : Fin 0 → ℝ) i • atLink (es i) (Xs i)) V₀))).congr_of_eventuallyEq
      (Eventually.of_forall fun t => ?_)
    rw [Subsingleton.elim t 0]
  have hr : 0 ≤ r := (Real.sqrt_nonneg _).trans (hV (es ⟨0, hk⟩)).le
  set A : (Fin k → ℝ) → Field Rc (Lie N) := fun t => ∑ i, t i • atLink (es i) (Xs i)
  set S : Finset (Link Rc) := Finset.univ.image es
  have hA : ∀ t f, A t f = ∑ i, t i • atLink (es i) (Xs i) f := fun t f => by
    simp only [A, Finset.sum_apply, Pi.smul_apply]
  -- the coordinates
  set g : Link Rc → (Fin k → ℝ) → Lie N := fun f t => h.Lg ((expSU (A t f) * V₀ f : SU N) : YMFlow.Lib.SUChart.Mat N)
  have hA0 : ∀ f, A 0 f = 0 := fun f => by rw [hA]; simp
  have hg : ∀ f, ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (g f) 0 := fun f => by
    have e1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun t : Fin k → ℝ => ((expSU (A t f) * V₀ f : SU N) : YMFlow.Lib.SUChart.Mat N) := by
      have e2 := contDiff_expMat (N := N) (n := ((⊤ : ℕ∞) : WithTop ℕ∞))
        (∑ i, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ) i).smulRight (atLink (es i) (Xs i) f))
      have e3 : ∀ t : Fin k → ℝ, (∑ i, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ) i).smulRight
          (atLink (es i) (Xs i) f)) t = A t f := fun t => by
        rw [hA, _root_.sum_apply]; rfl
      simp only [e3] at e2
      exact e2.mul contDiff_const
    have e4 : expSU (A 0 f) * V₀ f = V₀ f := by rw [hA0, YMFlow.Lib.SUChart.expSU_zero', one_mul]
    have e5 := h.Lg_smooth ((hV f).trans hr1)
    rw [← e4] at e5
    exact ContDiffAt.comp (g := h.Lg) (0 : Fin k → ℝ) e5 e1.contDiffAt
  have hs : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun t => logC V₀ + ∑ f ∈ S, lp.singleContinuousLinearMap ℝ (fun _ : Link Rc => Lie N) ∞ f
        (g f t - logSU (V₀ f))) 0 :=
    contDiffAt_const.add (ContDiffAt.sum fun f _ =>
      (lp.singleContinuousLinearMap ℝ (fun _ : Link Rc => Lie N) ∞ f).contDiff.contDiffAt.comp 0
        ((hg f).sub contDiffAt_const))
  refine hs.congr_of_eventuallyEq ?_
  filter_upwards [slice_ball h hV es Xs] with t ht
  ext1; funext f
  rw [(logC_spec h hr hr1 ht).2.2 f]
  have e6 : (logC V₀ + ∑ f ∈ S, lp.singleContinuousLinearMap ℝ (fun _ : Link Rc => Lie N) ∞ f
      (g f t - logSU (V₀ f)) : lp (fun _ : Link Rc => Lie N) ∞) f =
      logSU (V₀ f) + ∑ f' ∈ S, (Pi.single f' (g f' t - logSU (V₀ f')) : Link Rc → Lie N) f := by
    rw [lp.coeFn_add, Pi.add_apply, (logC_spec h hr hr1 fun f => (hV f).le).2.2 f, lp.coeFn_sum, Finset.sum_apply]
    rfl
  rw [e6]
  by_cases hf : f ∈ S
  · rw [Finset.sum_eq_single f (fun f' _ h' => Pi.single_eq_of_ne (Ne.symm h') _) fun h' => absurd hf h',
      Pi.single_eq_same, add_sub_cancel]
    exact (h.Lg_eq ((ht f).trans_lt hr1)).symm
  · rw [Finset.sum_eq_zero fun f' hf' => Pi.single_eq_of_ne (fun h' : f = f' => hf (by rw [h']; exact hf')) _, add_zero]
    have : A t f = 0 := by
      rw [hA]
      refine Finset.sum_eq_zero fun i _ => ?_
      have : atLink (es i) (Xs i) f = 0 :=
        Pi.single_eq_of_ne (fun h' : f = es i => hf (by rw [h']; exact Finset.mem_image_of_mem _ (Finset.mem_univ i))) _
      rw [this, smul_zero]
    show logSU (expSU (A t f) * V₀ f) = _
    rw [this, YMFlow.Lib.SUChart.expSU_zero', one_mul]

end YMFlow.Lib.Critical

namespace YMFlow.Lib.Critical

open scoped ENNReal Topology
open Filter
variable {N : ℕ} {ε : ℝ} {c₁ : ℝ} {R Rc : Type} [CommRing R] [CommRing Rc] [DecidableEq R] {c : ℝ} {Cj : ℕ → ℝ}
  {K : Construction N ε} {W : LocalTerms N c Cj} {h : SUFacts N c₁} {L : Lat R Rc}

omit [DecidableEq R] in
theorem UZ_jA (A : FE L.Fr (Lie N)) : L.UZ (jA N L A) = expField (L.extF (⇑A)) := by
  funext g
  unfold expField
  by_cases hg : L.tree g
  · rw [L.UZ_tree _ hg, L.extF_tree _ hg, YMFlow.Lib.SUChart.expSU_zero']
  · have h1 := L.UZ_free (jA N L A) ⟨g, hg⟩
    have h2 : (jA N L A).2.1 ⟨g, hg⟩ = 0 := rfl
    rw [h2, YMFlow.Lib.SUChart.expSU_zero', mul_one] at h1
    rw [h1, L.extF_free _ ⟨g, hg⟩]
    rfl

end YMFlow.Lib.Critical

namespace YMFlow.Lib.Critical

variable {s : ℕ+}

/-- A sum of `e^{-l δ}` whose indices embed in the links of `ℤ⁴` with the distances `δ` to the origin. -/
theorem exp_sum_le {ι : Type} (φ : ι → Link ℤ) (hφ : Function.Injective φ) {δ : ι → ℝ}
    (hδ : ∀ i, δ i = (pdist (φ i).1 0 : ℝ)) {l : ℝ} (hl : 0 < l) :
    Summable (fun i => Real.exp (-(l * δ i))) ∧ ∑' i, Real.exp (-(l * δ i)) ≤ YMFlow.Lib.Misc.S l := by
  have hs : Summable (fun i => Real.exp (-(l * δ i))) :=
    ((YMFlow.Lib.Series.summable_exp_link hl).comp_injective hφ).congr fun i => by rw [Function.comp_apply, hδ]
  exact ⟨hs, hs.tsum_le_tsum_of_inj φ hφ (fun _ _ => (Real.exp_pos _).le) (fun i => by rw [hδ]) (YMFlow.Lib.Series.summable_exp_link hl)⟩

end YMFlow.Lib.Critical

namespace YMFlow.Lib.Critical

theorem latZ_rows (b : ℕ) (hb : 0 < b) : ExpRows (latZ b hb) YMFlow.Lib.Misc.S := fun l hl =>
  ⟨YMFlow.Lib.Misc.S_nonneg l, fun e => exp_sum_le (fun e' : (latZ b hb).Fr => (e'.1.1 - e.1.1, e'.1.2)) (fun a a' h => by
    have h' : (a.1.1 - e.1.1, a.1.2) = (a'.1.1 - e.1.1, a'.1.2) := h
    exact Subtype.ext (Prod.ext (sub_left_inj.1 (Prod.mk.inj h').1) (Prod.mk.inj h').2)) (fun e' => by
      show (ldist e.1 e'.1 : ℝ) = _
      rw [ldist_comm]
      simp [ldist, pdist]) hl⟩

end YMFlow.Lib.Critical

namespace YMFlow.Lib.Critical

open MeasureTheory Set
variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

/-- A small Lie algebra element has a small exponential. -/
theorem exists_delta (hN : 1 ≤ N) {ε' : ℝ} (hε' : 0 < ε') :
    ∃ δ : ℝ, 0 < δ ∧ ∀ X : Lie N, ‖X‖ < δ → absSU (expSU X) < ε' := by
  have hc : ContinuousAt (fun X : Lie N => absSU (expSU X)) 0 :=
    (YMFlow.Lib.Misc.continuous_absSU.comp YMFlow.Lib.SUChart.continuous_expSU).continuousAt
  obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.1 hc ε' hε'
  refine ⟨δ, hδ, fun X hX => ?_⟩
  have := h (x := X) (by simpa using hX)
  rw [YMFlow.Lib.SUChart.expSU_zero', absSU_one hN, Real.dist_eq, sub_zero] at this
  exact (le_abs_self _).trans_lt this

end YMFlow.Lib.Critical

namespace YMFlow.Lib.Critical

open scoped ENNReal Topology
open Filter
variable {N : ℕ} {ε : ℝ} {c₁ : ℝ} {R Rc : Type} [CommRing R] [CommRing Rc] [DecidableEq R] {c : ℝ} {Cj : ℕ → ℝ}
  {K : Construction N ε} {W : LocalTerms N c Cj} {h : SUFacts N c₁} {L : Lat R Rc}

/-- The first derivatives of the terms of the action vanish. -/
theorem derivX_one_zero (S : Finset (Link ℤ)) (c : S → Lie N) : derivX (W.a S) S 1 1 (fun _ => c) = 0 := by
  classical
  have h1 : ∀ (g : S) (X : Lie N), derivX (W.a S) S 1 1 (fun _ => Pi.single g X) = 0 := fun g X => by
    have h2 := YMFlow.Lib.Taylor.derivForm_apply (W.a S) S (fun _ : Fin 1 => g.1) (fun _ => X)
    rw [YMFlow.Lib.SUChart.derivForm_one_zero (W.a S) (W.gauge S), dif_pos fun _ => g.2] at h2
    exact h2.symm
  have h3 : ∀ c : S → Lie N, derivX (W.a S) S 1 1 (fun _ => c) =
      continuousMultilinearCurryFin1 ℝ (S → Lie N) ℝ (derivX (W.a S) S 1 1) c := fun c => by
    rw [continuousMultilinearCurryFin1_apply]
    congr 1
  rw [h3, show c = ∑ g, Pi.single g (c g) from (Finset.univ_sum_single c).symm, map_sum]
  exact Finset.sum_eq_zero fun g _ => by rw [← h3]; exact h1 g _

end YMFlow.Lib.Critical

namespace YMFlow.Lib.Critical

open scoped ENNReal Topology Matrix
open Filter
variable {N : ℕ} {ε : ℝ} {c₁ : ℝ} {c : ℝ} {Cj : ℕ → ℝ}
  {K : Construction N ε} {h : SUFacts N c₁} {Lc Lf : ℕ+}

theorem summable_aX (W : LocalTerms N c Cj) (U : Finset (Link ℤ) → Field ℤ (SU N)) :
    Summable fun X => W.a X (U X) := by
  refine Summable.of_norm_bounded (YMFlow.Lib.OneStep.summable_cNorm W 0) fun X => ?_
  have h1 := YMFlow.Lib.Taylor.norm_derivX_le_cNorm_PerRule (YMFlow.Lib.OneStep.cNorm_ne_top W X 0) (U X) le_rfl
  rw [derivX, norm_iteratedFDeriv_zero] at h1
  have h2 : chart (W.a X) X (U X) 0 = W.a X (U X) := by
    unfold chart
    congr 1
    funext e
    simp [expMul, extendZero, YMFlow.Lib.SUChart.expSU_zero']
  rwa [h2] at h1

end YMFlow.Lib.Critical

namespace YMFlow.Lib.Critical

variable {s : ℕ+}

/-- The link distance on a torus is a distance. -/
theorem pd_torus (L : ℕ+) : YMFlow.Lib.Resolvent.PDist fun e e' : Link (Torus L) => (ldist e e' : ℝ) :=
  ⟨fun _ _ => Nat.cast_nonneg _, fun e => by exact_mod_cast YMFlow.Lib.LatticeSym.pdist_self e.1,
    fun e e' => by exact_mod_cast YMFlow.Lib.LatticeSym.pdist_comm e.1 e'.1,
    fun e e' e'' => by exact_mod_cast YMFlow.Lib.LatticeSym.pdist_triangle_Realise e.1 e'.1 e''.1⟩

end YMFlow.Lib.Critical

namespace YMFlow.Lib.Critical

/-- The torus of side `L_f = b L_c`. -/
def latT (b : ℕ) (Lc Lf : ℕ+) (hL : (Lf : ℕ) = b * Lc) : Lat (Torus Lf) (Torus Lc) where
  tree := inTreeT b
  rdW x e := projLink Lf (e.1 + liftPt x, e.2)
  rdQ f e := projLink Lf (e.1 + coarseZ b (liftPt f.1), e.2)
  d e e' := ldist e e'
  pd := pd_torus Lf
  injW e x x' h := by
    funext i
    have h1 := congrFun (congrArg Prod.fst h) i
    simpa [projLink, proj, liftPt] using h1
  injQ e f f' h2 h := by
    have hb : 0 < b := Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_mul] at hL; exact Lf.pos.ne' hL
    refine Prod.ext (funext fun i => ?_) h2
    have h1 := congrFun (congrArg Prod.fst h) i
    simp only [projLink, proj, coarseZ, liftPt, Pi.add_apply, Int.cast_add, add_right_inj] at h1
    have h3 : ((b * (f.1 i).val : ℕ) : ZMod (Lf : ℕ)) = ((b * (f'.1 i).val : ℕ) : ZMod (Lf : ℕ)) := by
      exact_mod_cast h1
    have lt : ∀ z : Torus Lc, b * z.val < (Lf : ℕ) := fun z => by
      rw [hL]; exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt z) hb
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (lt _), Nat.mod_eq_of_lt (lt _)] at h3
    exact ZMod.val_injective _ (Nat.eq_of_mul_eq_mul_left hb h3)
  lipW x e e' := by
    have h := YMFlow.Lib.LatticeSym.pdist_proj_le Lf (e.1 + liftPt x) (e'.1 + liftPt x)
    have h2 : pdist (e.1 + liftPt x) (e'.1 + liftPt x) = pdist e.1 e'.1 := by simp [pdist]
    rw [h2] at h
    exact_mod_cast h
  lipQ f e e' := by
    have h := YMFlow.Lib.LatticeSym.pdist_proj_le Lf (e.1 + coarseZ b (liftPt f.1)) (e'.1 + coarseZ b (liftPt f.1))
    have h2 : pdist (e.1 + coarseZ b (liftPt f.1)) (e'.1 + coarseZ b (liftPt f.1)) = pdist e.1 e'.1 := by
      simp [pdist]
    rw [h2] at h
    exact_mod_cast h

theorem latT_rows (b : ℕ) (Lc Lf : ℕ+) (hL : (Lf : ℕ) = b * Lc) : ExpRows (latT b Lc Lf hL) YMFlow.Lib.Misc.S := fun l hl =>
  ⟨YMFlow.Lib.Misc.S_nonneg l, fun e => exp_sum_le
    (fun e' : (latT b Lc Lf hL).Fr => (fun i => ZMod.valMinAbs (e'.1.1 i - e.1.1 i), e'.1.2)) (fun a a' h => by
      have h' : ((fun i => ZMod.valMinAbs (a.1.1 i - e.1.1 i) : Pt ℤ), a.1.2) =
        ((fun i => ZMod.valMinAbs (a'.1.1 i - e.1.1 i) : Pt ℤ), a'.1.2) := h
      refine Subtype.ext (Prod.ext (funext fun i => ?_) (Prod.mk.inj h').2)
      have h1 := congrFun (Prod.mk.inj h').1 i
      exact sub_left_inj.1 (ZMod.injective_valMinAbs h1)) (fun e' => by
        show (ldist e.1 e'.1 : ℝ) = _
        have h1 : ldist e.1 e'.1 = pdist e'.1.1 e.1.1 := YMFlow.Lib.LatticeSym.pdist_comm _ _
        rw [h1]
        unfold pdist
        simp only [Pi.zero_apply, sub_zero]
        rfl) hl⟩

end YMFlow.Lib.Critical

namespace YMFlow.Lib.Critical

open scoped ENNReal Topology Matrix
open Filter
variable {N : ℕ} {ε : ℝ} {c₁ : ℝ} {c : ℝ} {Cj : ℕ → ℝ}
  {K : Construction N ε} {h : SUFacts N c₁} {Lc Lf : ℕ+}

/-- The torus of the construction. -/
abbrev LT (K : Construction N ε) (Lc Lf : ℕ+) (hL : (Lf : ℕ) = K.b * Lc) : Lat (Torus Lf) (Torus Lc) :=
  latT K.b Lc Lf hL

end YMFlow.Lib.Critical

namespace YMFlow.Lib.Critical

open scoped ENNReal Topology Matrix
open Filter
variable {N : ℕ} {ε : ℝ} {c₁ : ℝ} {c : ℝ} {Cj : ℕ → ℝ}
  {K : Construction N ε} {h : SUFacts N c₁} {Lc Lf : ℕ+}
variable {W0 : LocalAction N c Cj}

instance fintypeFrT (hL : (Lf : ℕ) = K.b * Lc) : Fintype (LT K Lc Lf hL).Fr :=
  inferInstanceAs (Fintype (FreeT K.b Lf))

end YMFlow.Lib.Critical

namespace YMFlow.Lib.Critical

open scoped ENNReal Topology Matrix
open Filter
variable {N : ℕ} {ε : ℝ} {c₁ : ℝ} {c : ℝ} {Cj : ℕ → ℝ}
  {K : Construction N ε} {h : SUFacts N c₁} {W0 : LocalAction N c Cj} {Lc Lf : ℕ+}
  {η CG cM r ρB : ℝ}

theorem isCriticalT_iff (hL : (Lf : ℕ) = K.b * Lc) (V : Field (Torus Lc) (SU N)) (U : Field (Torus Lf) (SU N)) :
    IsCriticalT K W0 r V U ↔ LCrit (LT K Lc Lf hL) (PsiT K W0 Lc Lf) r V U := by
  have h1 : ∀ (e : Link (Torus Lf)) (X : Lie N),
      HasDerivAt (fun s : ℝ => torusPhi K W0 (expMul (s • atLink e X) U) V) 0 0 ↔
      HasDerivAt (fun s : ℝ => PsiT K W0 Lc Lf V U (expMul (s • atLink e X) U)) 0 0 := fun e X =>
    (hasDerivAt_sub_const_iff (torusPhi K W0 U V)).symm
  exact ⟨fun H => ⟨H.2.1, fun e he X => (h1 e X).1 (H.2.2 e he X)⟩,
    fun H => ⟨hL, H.1, fun e he X => (h1 e X).2 (H.2 e he X)⟩⟩

theorem lcH_T (hL : (Lf : ℕ) = K.b * Lc) (V : Field (Torus Lc) (SU N)) (U : Field (Torus Lf) (SU N))
    (p p' : FreeLinkT K.b Lf N) :
    critHessT K W0 V U p p' = lcH (LT K Lc Lf hL) (PsiT K W0 Lc Lf) V U p p' := (iter2_sub_const _ _ _ _).symm

theorem leH_T (hL : (Lf : ℕ) = K.b * Lc) (V : Field (Torus Lc) (SU N)) (A₀ : Field (Torus Lf) (Lie N))
    (p p' : FreeLinkT K.b Lf N) :
    hessExpT K W0 V A₀ p p' = leH (LT K Lc Lf hL) (PsiT K W0 Lc Lf) V A₀ p p' := (iter2_sub_const _ _ _ _).symm

end YMFlow.Lib.Critical

namespace YMFlow.Lib.Critical

open scoped Topology Matrix.Norms.Frobenius
variable {N : ℕ} {ε : ℝ} {c₁ : ℝ}

/-- `ρ(exp(β) q_i(exp(A)exp(a))⁻¹)`. -/
def FQ (K : Construction N ε) (i : Dir) (w : PS N (YMFlow.Lib.Taylor.XB K) × Lie N) : ℝ :=
  rho (expSU w.2 * (K.q i (UF (YMFlow.Lib.Taylor.XB K) w.1))⁻¹)

/-- The entries of `q_i(exp(A)exp(a))` are `C^∞` at every small point. -/
theorem qUF_smooth (K : Construction N ε) (h : SUFacts N c₁) (i : Dir) {p₀ : PS N (YMFlow.Lib.Taylor.XB K)}
    (hp : ‖p₀‖ ≤ c₁ / 8) (hδ : 8 * ‖p₀‖ ≤ K.δ₀) :
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p => fun s t =>
      ((K.q i (UF (YMFlow.Lib.Taylor.XB K) p) : SU N) : Matrix (Fin N) (Fin N) ℂ) s t : PS N (YMFlow.Lib.Taylor.XB K) →
        Fin N → Fin N → ℂ) p₀ := by
  obtain ⟨δ₁, hδ₁, hqs⟩ := K.q_smooth
  have h1 := hqs i (UF (YMFlow.Lib.Taylor.XB K) p₀) fun P _ =>
    (absSU_hol_le h (absSU_UF_le h p₀) P).trans_lt (by linarith)
  refine contDiffAt_infty.2 fun k => ?_
  obtain ⟨Kj, hK0, hK⟩ := h.exists_lam_jets
  have hl := (lamV_jets h hK0 hK hp k).1
  have hg : ContDiffAt ℝ k (chartSU (K.q i) (YMFlow.Lib.Taylor.XB K) (UF (YMFlow.Lib.Taylor.XB K) p₀)) (lamV h p₀ p₀) := by
    rw [lamV_self]; exact h1.of_le (by exact_mod_cast le_top)
  exact (hg.comp p₀ hl).congr_of_eventuallyEq (comp_UF_eventually h
    (fun U => fun s t => ((K.q i U : SU N) : Matrix (Fin N) (Fin N) ℂ) s t) hp)

end YMFlow.Lib.Critical

namespace YMFlow.Lib.Critical

open scoped ENNReal Topology
variable {N : ℕ} {ε : ℝ} {c₁ : ℝ}
variable {R Rc : Type} [CommRing R] [CommRing Rc]

/-- The constants of the jets of the local functions. -/
structure JetC (K : Construction N ε) (h : SUFacts N c₁) where
  /-- The radius. -/
  ρ : ℝ
  /-- The jets of `λ`. -/
  KJ : ℕ → ℝ
  /-- The jets of `FQ`. -/
  CQ : ℕ → ℝ
  ρ_pos : 0 < ρ
  ρ_le : ρ ≤ c₁ / 8
  ρ_le' : 8 * ρ ≤ K.δ₀
  KJ_nonneg : ∀ k, 0 ≤ KJ k
  hKJ : ∀ p₀ : Lie N × Lie N, ‖p₀‖ ≤ c₁ / 8 → ∀ k : ℕ, ContDiffAt ℝ k (h.lam p₀) p₀ ∧
    ‖iteratedFDeriv ℝ k (h.lam p₀) p₀‖ ≤ KJ k
  CQ_nonneg : ∀ k, 0 ≤ CQ k
  hCQ : ∀ i, ∀ w : PS N (YMFlow.Lib.Taylor.XB K) × Lie N, ‖w‖ ≤ ρ →
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (FQ K i) w ∧ ∀ k, ‖iteratedFDeriv ℝ k (FQ K i) w‖ ≤ CQ k

end YMFlow.Lib.Critical

namespace YMFlow.Lib.Critical

open scoped ENNReal Topology
variable {N : ℕ} {ε : ℝ} {c₁ : ℝ}
variable {R Rc : Type} [CommRing R] [CommRing Rc]
variable {c : ℝ} {Cj : ℕ → ℝ}

/-- **The family of the terms** of `Φ(exp(A)exp(a), exp(B))`. -/
def latFam (K : Construction N ε) (W : LocalTerms N c Cj) (KJ CQ : ℕ → ℝ) (L : Lat R Rc) :
    LocalFam L.Fr (L.YP N) (Lie N) where
  J := (Pt R × Finset (Link ℤ)) ⊕ Link Rc
  S := Sum.elim (fun p => L.frS p.2 (L.rdW p.1)) fun f => L.frS (YMFlow.Lib.Taylor.XB K) (L.rdQ f)
  τ := Sum.elim (fun p z => W.a p.2 fun e => L.UZ z (L.rdW p.1 e))
    fun f z => rho (expSU (z.2.2 f) * (K.q f.2 fun e => L.UZ z (L.rdQ f e))⁻¹)
  b := Sum.elim (fun p => bW W KJ p.2) fun _ => CQ

end YMFlow.Lib.Critical

namespace YMFlow.Lib.Critical

open scoped ENNReal Topology
variable {N : ℕ} {ε : ℝ} {c₁ : ℝ}
variable {R Rc : Type} [CommRing R] [CommRing Rc]
variable {c : ℝ} {Cj : ℕ → ℝ}
variable {K : Construction N ε} {W : LocalTerms N c Cj} {KJ CQ : ℕ → ℝ} {L : Lat R Rc}

theorem latFam_τ_inl (p : Pt R × Finset (Link ℤ)) :
    (latFam K W KJ CQ L).τ (.inl p) = FW (W.a p.2) p.2 ∘ L.prS p.2 (L.rdW p.1) := by
  funext z
  exact W.dep p.2 _ _ fun e he => (L.UF_prS (L.rdW p.1) z he).symm

/-- The terms depend only on the field and the coarse field. -/
theorem latFam_τ_congr (t : (latFam K W KJ CQ L).J) {z z' : L.ZP N} (h1 : L.UZ z = L.UZ z')
    (h2 : z.2.2 = z'.2.2) : (latFam K W KJ CQ L).τ t z = (latFam K W KJ CQ L).τ t z' := by
  rcases t with p | f
  · show W.a p.2 _ = W.a p.2 _
    rw [h1]
  · show rho (_ * (K.q f.2 _)⁻¹) = rho (_ * (K.q f.2 _)⁻¹)
    rw [h1, h2]

end YMFlow.Lib.Critical

namespace YMFlow.Lib.Critical

open scoped ENNReal Topology
variable {N : ℕ} {ε : ℝ} {c₁ : ℝ} {R Rc : Type} [CommRing R] [CommRing Rc] {c : ℝ} {Cj : ℕ → ℝ}
  {K : Construction N ε} {W : LocalTerms N c Cj} {KJ CQ : ℕ → ℝ} {L : Lat R Rc}

/-- The decay constants. -/
def decM (K : Construction N ε) (W : LocalTerms N c Cj) (KJ CQ : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑' S, wW W KJ k S + ∑ _i : Dir, ((YMFlow.Lib.Taylor.XB K).card : ℝ) *
    (CQ k * ((YMFlow.Lib.Taylor.XB K).card * Real.exp (c / 2 * dOrigin (YMFlow.Lib.Taylor.XB K))))

theorem latFam_weight (W : LocalTerms N c Cj) (hK : ∀ k, 0 ≤ KJ k) (hC : ∀ k, 0 ≤ CQ k) (L : Lat R Rc) (k : ℕ)
    (e : L.Fr) [DecidableEq L.Fr] :
    Summable (fun t => (latFam K W KJ CQ L).bAt e k t *
        ∑ e' ∈ (latFam K W KJ CQ L).S t, Real.exp (c / 2 * L.dF e e')) ∧
      ∑' t, (latFam K W KJ CQ L).bAt e k t *
        ∑ e' ∈ (latFam K W KJ CQ L).S t, Real.exp (c / 2 * L.dF e e') ≤ decM K W KJ CQ k := by
  classical
  have hν : 0 ≤ c / 2 := (half_pos W.c_pos).le
  have e1 : ∀ p : Pt R × Finset (Link ℤ), (latFam K W KJ CQ L).bAt e k (.inl p) =
      if e ∈ L.frS p.2 (L.rdW p.1) then bW W KJ p.2 k else 0 := fun p => by
    unfold LocalFam.bAt; exact if_congr Iff.rfl rfl rfl
  have e2 : ∀ f : Link Rc, (latFam K W KJ CQ L).bAt e k (.inr f) =
      if e ∈ L.frS (YMFlow.Lib.Taylor.XB K) (L.rdQ f) then CQ k else 0 := fun f => by
    unfold LocalFam.bAt; exact if_congr Iff.rfl rfl rfl
  have hs : ∀ s : Finset L.Fr, 0 ≤ ∑ e' ∈ s, Real.exp (c / 2 * L.dF e e') := fun s =>
    Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
  refine summable_union ?_ ?_
  · simp only [e1]
    refine summable_pairs (H := wW W KJ k) (fun p => mul_nonneg ?_ (hs _)) (wW_summable W hK k) fun S => ?_
    · split_ifs
      · exact bW_nonneg W hK _ k
      · exact le_rfl
    · have hG := bW_nonneg W hK S k
      refine summable_le (fun x => mul_nonneg ?_ (hs _)) (fun x =>
        weight_le hν hG S (L.rdW x) (L.lipW x) e)
        (few_terms S (p := fun e₁ x => L.rdW x e₁ = e.1) (fun e₁ x x' h h' => L.injW e₁ x x' (h.trans h'.symm))
          (by positivity))
      split_ifs
      · exact hG
      · exact le_rfl
  · simp only [e2]
    have hG := hC k
    have hG' : 0 ≤ CQ k * ((YMFlow.Lib.Taylor.XB K).card * Real.exp (c / 2 * dOrigin (YMFlow.Lib.Taylor.XB K))) := by positivity
    refine summable_le (fun f => mul_nonneg ?_ (hs _)) (fun f => weight_le hν hG (YMFlow.Lib.Taylor.XB K) (L.rdQ f) (L.lipQ f) e)
      (few_terms_kinds (YMFlow.Lib.Taylor.XB K) (fun f : Link Rc => f.2) (p := fun e₁ f => L.rdQ f e₁ = e.1)
        (fun e₁ f f' h0 h h' => L.injQ e₁ f f' h0 (h.trans h'.symm)) hG')
    split_ifs
    · exact hG
    · exact le_rfl

theorem latFam_b_nonneg (hK : ∀ k, 0 ≤ KJ k) (hC : ∀ k, 0 ≤ CQ k) (t : (latFam K W KJ CQ L).J) (k : ℕ) :
    0 ≤ (latFam K W KJ CQ L).b t k := by
  rcases t with p | f
  · exact bW_nonneg W hK _ k
  · exact hC k

/-- The unweighted sums. -/
theorem latFam_sum (W : LocalTerms N c Cj) (hK : ∀ k, 0 ≤ KJ k) (hC : ∀ k, 0 ≤ CQ k) (L : Lat R Rc) (k : ℕ)
    (e : L.Fr) [DecidableEq L.Fr] :
    Summable ((latFam K W KJ CQ L).bAt e k) ∧ ∑' t, (latFam K W KJ CQ L).bAt e k t ≤ decM K W KJ CQ k := by
  have h0 : ∀ t, 0 ≤ (latFam K W KJ CQ L).bAt e k t := fun t => by
    unfold LocalFam.bAt
    split_ifs
    · exact latFam_b_nonneg hK hC t k
    · exact le_rfl
  refine summable_le h0 (fun t => ?_) (latFam_weight W hK hC L k e)
  by_cases he : e ∈ (latFam K W KJ CQ L).S t
  · exact le_mul_of_one_le_right (h0 t) (exp_sum_ge_one _ e t _ he)
  · unfold LocalFam.bAt
    rw [if_neg he, zero_mul]

theorem decM_nonneg (K : Construction N ε) (W : LocalTerms N c Cj) (hK : ∀ k, 0 ≤ KJ k) (hC : ∀ k, 0 ≤ CQ k)
    (k : ℕ) : 0 ≤ decM K W KJ CQ k :=
  add_nonneg (tsum_nonneg fun S => mul_nonneg (by positivity) (mul_nonneg (bW_nonneg W hK S k) (by positivity)))
    (Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity) (mul_nonneg (hC k) (by positivity)))

theorem latFam_decay (K : Construction N ε) (W : LocalTerms N c Cj) {h : SUFacts N c₁} (D : JetC K h) (L : Lat R Rc)
    [DecidableEq L.Fr] :
    (latFam K W D.KJ D.CQ L).Decay L.dF (c / 2) (decM K W D.KJ D.CQ) :=
  ⟨L.pdF.nonneg, (half_pos W.c_pos).le, fun k e => (latFam_weight W D.KJ_nonneg D.CQ_nonneg L k e).1,
    fun k e => (latFam_weight W D.KJ_nonneg D.CQ_nonneg L k e).2⟩

end YMFlow.Lib.Critical

namespace YMFlow.Lib.Critical.Lat

open scoped ENNReal Topology
open Filter
variable {N : ℕ} {ε : ℝ} {c₁ : ℝ} {R Rc : Type} [CommRing R] [CommRing Rc] [DecidableEq R] {c : ℝ} {Cj : ℕ → ℝ}
  {K : Construction N ε} {W : LocalTerms N c Cj}
variable (L : Lat R Rc)

/-- `Ψ V U₀ U` is the sum of the differences of the terms. -/
def PhiOf (K : Construction N ε) (W : LocalTerms N c Cj) (KJ CQ : ℕ → ℝ) (ρ : ℝ)
    (Ψ : Field Rc (SU N) → Field R (SU N) → Field R (SU N) → ℝ) : Prop :=
  ∀ z ∈ Metric.ball (0 : L.ZP N) ρ, ∀ z' ∈ Metric.ball (0 : L.ZP N) ρ, z'.2 = z.2 →
    (∃ F : Finset L.Fr, ∀ e ∉ F, z'.1 e = z.1 e) →
    Ψ (fun f => expSU (z.2.2 f)) (L.UZ z) (L.UZ z') =
      ∑' t, ((latFam K W KJ CQ L).τ t z' - (latFam K W KJ CQ L).τ t z)

end YMFlow.Lib.Critical.Lat

namespace YMFlow.Lib.Critical.Lat.PhiOf

open scoped ENNReal Topology
open Filter
variable {N : ℕ} {ε : ℝ} {c₁ : ℝ} {R Rc : Type} [CommRing R] [CommRing Rc] [DecidableEq R] {c : ℝ} {Cj : ℕ → ℝ}
  {K : Construction N ε} {W : LocalTerms N c Cj}
variable (L : Lat R Rc)
variable {L}
variable {h : SUFacts N c₁} {D : JetC K h} {Ψ : Field Rc (SU N) → Field R (SU N) → Field R (SU N) → ℝ}

/-- Near `0` the function along a slice is the sum of the differences. -/
theorem slice (hΨ : L.PhiOf K W D.KJ D.CQ D.ρ Ψ) {z : L.ZP N} (hz : z ∈ Metric.ball 0 D.ρ) {k : ℕ}
    (es : Fin k → L.Fr) (Xs : Fin k → Lie N) :
    (fun t => Ψ (fun f => expSU (z.2.2 f)) (L.UZ z) (L.UZ (z + L.slc es Xs t))) =ᶠ[𝓝 0]
      (latFam K W D.KJ D.CQ L).sliceDiff fun t => z + L.slc es Xs t := by
  have hc : ContinuousAt (fun t => z + L.slc es Xs t) 0 := by fun_prop
  have h0 : z + L.slc es Xs 0 = z := by rw [map_zero, add_zero]
  have := hc.preimage_mem_nhds (t := Metric.ball 0 D.ρ) (by rw [h0]; exact Metric.isOpen_ball.mem_nhds hz)
  filter_upwards [this] with t ht
  rw [hΨ z hz _ ht (by rw [Prod.snd_add, slc_snd, add_zero])
    ⟨_, fun e he => by rw [Prod.fst_add, lp.coeFn_add, Pi.add_apply, L.slc_off es Xs t he, add_zero]⟩]
  unfold LocalFam.sliceDiff
  simp only [h0]

end YMFlow.Lib.Critical.Lat.PhiOf

namespace YMFlow.Lib.Critical

open scoped ENNReal Topology
open Filter
variable {N : ℕ} {ε : ℝ} {c₁ : ℝ} {R Rc : Type} [CommRing R] [CommRing Rc] [DecidableEq R] {c : ℝ} {Cj : ℕ → ℝ}
  {K : Construction N ε} {W : LocalTerms N c Cj} {h : SUFacts N c₁}

/-- The bounds of the derivatives of the gradient. -/
def gM (K : Construction N ε) (W : LocalTerms N c Cj) (D : JetC K h) (k : ℕ) : ℝ :=
  psum (LocalFam.gbd (Module.finrank ℝ (Lie N)) (decM K W D.KJ D.CQ)) k

end YMFlow.Lib.Critical

namespace YMFlow.Lib.Critical

open scoped ENNReal Topology
open Filter
variable {N : ℕ} {ε : ℝ} {c₁ : ℝ} {R Rc : Type} [CommRing R] [CommRing Rc] [DecidableEq R] {c : ℝ} {Cj : ℕ → ℝ}
  {K : Construction N ε} {W : LocalTerms N c Cj} {h : SUFacts N c₁}
variable {D : JetC K h} {L : Lat R Rc} {η CG cM : ℝ} {M Γ : L.Fr → L.Fr → ℝ}

omit [DecidableEq R] in
theorem zero_mem (D : JetC K h) (L : Lat R Rc) : (0 : L.ZP N) ∈ Metric.ball 0 D.ρ := Metric.mem_ball_self D.ρ_pos

/-- The gradient in the variables `(A,B)`. -/
def gAB (K : Construction N ε) (W : LocalTerms N c Cj) (D : JetC K h) (L : Lat R Rc) :
    FE L.Fr (Lie N) × lp (fun _ : Link Rc => Lie N) ∞ → FE L.Fr (Lie N) :=
  (latFam K W D.KJ D.CQ L).grad ∘ L.emb N

theorem gM_nonneg (K : Construction N ε) (W : LocalTerms N c Cj) (D : JetC K h) (k : ℕ) : 0 ≤ gM K W D k :=
  psum_nonneg (LocalFam.gbd_nonneg (decM_nonneg K W D.KJ_nonneg D.CQ_nonneg)) k

end YMFlow.Lib.Critical

namespace YMFlow.Lib.Critical

open scoped ENNReal Topology
open Filter
variable {N : ℕ} {ε : ℝ} {c₁ : ℝ} {R Rc : Type} [CommRing R] [CommRing Rc] [DecidableEq R] {c : ℝ} {Cj : ℕ → ℝ}
  {K : Construction N ε} {W : LocalTerms N c Cj} {h : SUFacts N c₁} {D : JetC K h}

theorem gAB_apply (L : Lat R Rc) (a : FE L.Fr (Lie N)) (B : lp (fun _ : Link Rc => Lie N) ∞) :
    gAB K W D L (a, B) = (latFam K W D.KJ D.CQ L).grad (a, (0, B)) := by
  unfold gAB
  rw [Function.comp_apply, emb_apply]

/-- The rate of decay of the inverse. -/
def lRate (K : Construction N ε) (W : LocalTerms N c Cj) (D : JetC K h) (G : ℝ) : ℝ :=
  c / 2 / (4 * G * decM K W D.KJ D.CQ 2 + 1)

theorem lRate_spec (K : Construction N ε) (W : LocalTerms N c Cj) (D : JetC K h) {G : ℝ} (hG : 0 ≤ G) :
    0 < lRate K W D G ∧ lRate K W D G ≤ c / 2 ∧
      2 * G * (lRate K W D G / (c / 2) * decM K W D.KJ D.CQ 2) ≤ 1 / 2 := by
  have hc := half_pos W.c_pos
  have hc0 : c ≠ 0 := W.c_pos.ne'
  have h2 := decM_nonneg K W D.KJ_nonneg D.CQ_nonneg 2
  unfold lRate
  set M₂ := decM K W D.KJ D.CQ 2
  have h3 : 0 ≤ G * M₂ := mul_nonneg hG h2
  have h4 : 0 < 4 * G * M₂ + 1 := by nlinarith
  refine ⟨by positivity, div_le_self hc.le (by nlinarith), ?_⟩
  have e : c / 2 / (4 * G * M₂ + 1) / (c / 2) = 1 / (4 * G * M₂ + 1) := by field_simp
  rw [e, show 2 * G * (1 / (4 * G * M₂ + 1) * M₂) = 2 * (G * M₂) / (4 * G * M₂ + 1) by ring, div_le_iff₀ h4]
  nlinarith

end YMFlow.Lib.Critical

namespace YMFlow.Lib.Critical

open scoped ENNReal Topology
open Filter
variable {N : ℕ} {ε : ℝ} {c₁ : ℝ} {R Rc : Type} [CommRing R] [CommRing Rc] [DecidableEq R] {c : ℝ} {Cj : ℕ → ℝ}
  {K : Construction N ε} {W : LocalTerms N c Cj} {h : SUFacts N c₁} {D : JetC K h} {L : Lat R Rc}

/-- The argument of `H_i` read by the term at `f`. -/
def rH (K : Construction N ε) (L : Lat R Rc) (f : Link Rc) : FE L.Fr (Lie N) →L[ℝ] YMFlow.Lib.Taylor.Cc K × Lie N :=
  (ContinuousLinearMap.inl ℝ _ _).comp (L.rdF (S := YMFlow.Lib.Taylor.XB K) (L.rdQ f))

omit [DecidableEq R] in
theorem tau_inl_jA (p : Pt R × Finset (Link ℤ)) (A : FE L.Fr (Lie N)) :
    (latFam K W D.KJ D.CQ L).τ (.inl p) (jA N L A) = chart (W.a p.2) p.2 1 (L.rdF (L.rdW p.1) A) := by
  show W.a p.2 (fun e => L.UZ (jA N L A) (L.rdW p.1 e)) = _
  rw [UZ_jA]
  refine W.dep p.2 _ _ fun e he => ?_
  show expSU _ = expSU _ * 1
  rw [mul_one, YMFlow.Lib.Taylor.extendZero_mem _ he]
  rfl

end YMFlow.Lib.Critical

namespace YMFlow.Lib.Critical

open scoped ENNReal Topology
variable {N : ℕ} {ε : ℝ} {c₁ : ℝ}
variable {R Rc : Type} [CommRing R] [CommRing Rc]
variable {c : ℝ} {Cj : ℕ → ℝ}
variable {K : Construction N ε} {W : LocalTerms N c Cj} {KJ CQ : ℕ → ℝ} {L : Lat R Rc}

theorem latFam_τ_inr (f : Link Rc) :
    (latFam K W KJ CQ L).τ (.inr f) = FQ K f.2 ∘ L.prQ (YMFlow.Lib.Taylor.XB K) f := by
  funext z
  show rho (_ * (K.q f.2 _)⁻¹) = rho (_ * (K.q f.2 _)⁻¹)
  rw [K.q_local f.2 (fun e => L.UZ z (L.rdQ f e)) (UF (YMFlow.Lib.Taylor.XB K) (L.prS (YMFlow.Lib.Taylor.XB K) (L.rdQ f) z)) fun e he =>
    (L.UF_prS (L.rdQ f) z (YMFlow.Lib.Taylor.mem_ballLinks_of_ldist he)).symm]
  rfl

end YMFlow.Lib.Critical

namespace YMFlow.Lib.Critical

open scoped ENNReal Topology
variable {N : ℕ} {ε : ℝ} {c₁ : ℝ} {R Rc : Type} [CommRing R] [CommRing Rc] {c : ℝ} {Cj : ℕ → ℝ}
  {K : Construction N ε} {W : LocalTerms N c Cj} {KJ CQ : ℕ → ℝ} {L : Lat R Rc}

/-- **The family is good** on the ball of radius `ρ`. -/
theorem latFam_good (K : Construction N ε) (W : LocalTerms N c Cj) {h : SUFacts N c₁} (D : JetC K h) (L : Lat R Rc)
    [DecidableEq L.Fr] : (latFam K W D.KJ D.CQ L).Good D.ρ := by
  have hτ : ∀ t, ∀ z ∈ Metric.ball (0 : L.ZP N) D.ρ, ∀ k : ℕ, ContDiffAt ℝ k ((latFam K W D.KJ D.CQ L).τ t) z ∧
      ‖iteratedFDeriv ℝ k ((latFam K W D.KJ D.CQ L).τ t) z‖ ≤ (latFam K W D.KJ D.CQ L).b t k := by
    intro t z hz k
    have hz' : ‖z‖ ≤ D.ρ := (mem_ball_zero_iff.1 hz).le
    rcases t with p | f
    · rw [latFam_τ_inl]
      have h1 : ‖L.prS p.2 (L.rdW p.1) z‖ ≤ c₁ / 8 := (L.norm_prS_apply_le _ _ z).trans (hz'.trans D.ρ_le)
      obtain ⟨h2, h3⟩ := FW_jets h D.KJ_nonneg D.hKJ (W.smooth p.2) h1 k
      refine ⟨h2.comp z (L.prS p.2 (L.rdW p.1)).contDiff.contDiffAt, ?_⟩
      exact (norm_iter_comp_clm_le (L.norm_prS_le p.2 (L.rdW p.1)) h2).trans
        (h3 _ fun m hm => YMFlow.Lib.Taylor.norm_derivX_le_cNorm_PerRule (YMFlow.Lib.OneStep.cNorm_ne_top W p.2 k) _ hm)
    · rw [latFam_τ_inr]
      have h1 : ‖L.prQ (YMFlow.Lib.Taylor.XB K) f z‖ ≤ D.ρ := (L.norm_prQ_apply_le _ _ z).trans hz'
      obtain ⟨h2, h3⟩ := D.hCQ f.2 _ h1
      have h2' := h2.of_le (m := (k : WithTop ℕ∞)) (by exact_mod_cast le_top)
      refine ⟨h2'.comp z (L.prQ (YMFlow.Lib.Taylor.XB K) f).contDiff.contDiffAt, ?_⟩
      exact (norm_iter_comp_clm_le (L.norm_prQ_le (YMFlow.Lib.Taylor.XB K) f) h2').trans (h3 k)
  refine ⟨fun t => contDiffOn_infty.2 fun k z hz => ((hτ t z hz k).1).contDiffWithinAt,
    fun t z hz k => (hτ t z hz k).2, latFam_b_nonneg D.KJ_nonneg D.CQ_nonneg, fun t z z' h2 h1 => ?_,
    fun k e => (latFam_sum W D.KJ_nonneg D.CQ_nonneg L k e).1,
    fun k => ⟨_, decM_nonneg K W D.KJ_nonneg D.CQ_nonneg k,
      fun e => (latFam_sum W D.KJ_nonneg D.CQ_nonneg L k e).2⟩⟩
  have key : ∀ g, (∀ hg : ¬ L.tree g, (⟨g, hg⟩ : L.Fr) ∈ (latFam K W D.KJ D.CQ L).S t) → L.UZ z g = L.UZ z' g := by
    intro g hg
    unfold Lat.UZ
    by_cases ht : L.tree g
    · simp only [L.extF_tree _ ht]
    · rw [h2, L.extF_free (⇑z.1) ⟨g, ht⟩, L.extF_free (⇑z'.1) ⟨g, ht⟩, h1 _ (hg ht)]
  rcases t with p | f
  · exact W.dep p.2 _ _ fun e he => key _ fun hg => L.mem_frS.2 ⟨e, he, rfl⟩
  · show rho (_ * (K.q f.2 _)⁻¹) = rho (_ * (K.q f.2 _)⁻¹)
    rw [h2, K.q_local f.2 (fun e => L.UZ z (L.rdQ f e)) (fun e => L.UZ z' (L.rdQ f e)) fun e he =>
      key _ fun hg => L.mem_frS.2 ⟨e, YMFlow.Lib.Taylor.mem_ballLinks_of_ldist he, rfl⟩]

end YMFlow.Lib.Critical

namespace YMFlow.Lib.Critical.Lat.PhiOf

open scoped ENNReal Topology
open Filter
variable {N : ℕ} {ε : ℝ} {c₁ : ℝ} {R Rc : Type} [CommRing R] [CommRing Rc] [DecidableEq R] {c : ℝ} {Cj : ℕ → ℝ}
  {K : Construction N ε} {W : LocalTerms N c Cj}
variable (L : Lat R Rc)
variable {L}
variable {h : SUFacts N c₁} {D : JetC K h} {Ψ : Field Rc (SU N) → Field R (SU N) → Field R (SU N) → ℝ}

/-- The second derivative along a slice. -/
theorem iter2 (hΨ : L.PhiOf K W D.KJ D.CQ D.ρ Ψ) {z : L.ZP N} (hz : z ∈ Metric.ball 0 D.ρ)
    (p p' : L.FL N) :
    iteratedFDeriv ℝ 2 (fun t => Ψ (fun f => expSU (z.2.2 f)) (L.UZ z)
      (L.UZ (z + L.slc ![(L.fl p).1, (L.fl p').1] ![bas (Lie N) p.1.2, bas (Lie N) p'.1.2] t))) 0
        (fun i => Pi.single i 1) =
      kmat (bas (Lie N)) ((latFam K W D.KJ D.CQ L).hk z) (L.fl p) (L.fl p') := by
  have hT := latFam_good K W D L
  rw [((hΨ.slice hz _ _).iteratedFDeriv ℝ 2).eq_of_nhds, hT.iter2_affine hz _ (L.slc_snd _ _)
    (fun s e he => L.slc_off _ _ s he), kmat, hT.inner_hk hz]
  simp only [slc_single]
  rfl

/-- The first derivative along a line. -/
theorem hasDeriv (hΨ : L.PhiOf K W D.KJ D.CQ D.ρ Ψ) {a : FE L.Fr (Lie N)}
    {B : lp (fun _ : Link Rc => Lie N) ∞} (hz : ((0, (a, B)) : L.ZP N) ∈ Metric.ball 0 D.ρ) (e : L.Fr) (X : Lie N) :
    HasDerivAt (fun s : ℝ => Ψ (fun f => expSU (B f)) (L.UZ (0, (a, B)))
      (expMul (s • atLink e.1 X) (L.UZ (0, (a, B)))))
      (inner ℝ ((latFam K W D.KJ D.CQ L).gradAt e (0, (a, B))) X) 0 := by
  have hT := latFam_good K W D L
  have h1 := hT.hasDerivAt_line hz (w := ιe (L.YP N) e X) (by rw [ιe_apply]) (F := {e}) fun e' he' => by
    rw [ιe_apply]
    exact lp.single_apply_ne (E := fun _ : L.Fr => Lie N) ∞ e X (by simpa using he')
  rw [Finset.sum_singleton, show (ιe (L.YP N) e X).1 e = X by rw [ιe_apply]; exact lp.single_apply_self _ _ _] at h1
  refine h1.congr_of_eventuallyEq ?_
  have hc : ContinuousAt (fun s : ℝ => fun _ : Fin 1 => s) 0 := by fun_prop
  have h2 := hc.eventually (hΨ.slice hz (fun _ : Fin 1 => e) fun _ => X)
  filter_upwards [h2] with s hs
  simp only [UZ_slcU, Fin.sum_univ_one] at hs
  rw [hs]
  simp [LocalFam.sliceDiff, slc_apply]

end YMFlow.Lib.Critical.Lat.PhiOf

namespace YMFlow.Lib.Critical

open scoped ENNReal Topology
open Filter
variable {N : ℕ} {ε : ℝ} {c₁ : ℝ} {R Rc : Type} [CommRing R] [CommRing Rc] [DecidableEq R] {c : ℝ} {Cj : ℕ → ℝ}
  {K : Construction N ε} {W : LocalTerms N c Cj}
variable {h : SUFacts N c₁} {D : JetC K h} {L : Lat R Rc}

/-- Two curves with the same field: the derivatives of every term agree. -/
theorem grad_change {z z' : L.ZP N} (hz : z ∈ Metric.ball 0 D.ρ) (hz' : z' ∈ Metric.ball 0 D.ρ)
    (hB : z.2.2 = z'.2.2) (e : L.Fr) (X : Lie N) {u : ℝ → Lie N} {u' : Lie N} (hu : HasDerivAt u u' 0) (hu0 : u 0 = 0)
    (hev : ∀ᶠ s in 𝓝 (0 : ℝ), L.UZ (z + ιe (L.YP N) e (s • X)) = L.UZ (z' + ιe (L.YP N) e (u s))) :
    inner ℝ ((latFam K W D.KJ D.CQ L).gradAt e z) X = inner ℝ ((latFam K W D.KJ D.CQ L).gradAt e z') u' := by
  have hT := latFam_good K W D L
  have key : ∀ (y : L.ZP N), y ∈ Metric.ball 0 D.ρ → ∀ Y : Lie N,
      inner ℝ ((latFam K W D.KJ D.CQ L).gradAt e y) Y =
        ∑' t, fderiv ℝ ((latFam K W D.KJ D.CQ L).τ t) y (ιe (L.YP N) e Y) := fun y hy Y => by
    rw [hT.tsum_fderiv_eq hy (by rw [ιe_apply]) (F := {e}) fun e' he' => by
      rw [ιe_apply]
      exact lp.single_apply_ne (E := fun _ : L.Fr => Lie N) ∞ e Y (by simpa using he')]
    rw [Finset.sum_singleton, ιe_apply]
    congr 1
    exact (lp.single_apply_self (E := fun _ : L.Fr => Lie N) ∞ e Y).symm
  rw [key z hz X, key z' hz' u']
  refine tsum_congr fun t => ?_
  have hd : ∀ y : L.ZP N, y ∈ Metric.ball 0 D.ρ → ∀ (v : ℝ → Lie N) (v' : Lie N), HasDerivAt v v' 0 → v 0 = 0 →
      HasDerivAt (fun s => (latFam K W D.KJ D.CQ L).τ t (y + ιe (L.YP N) e (v s)))
        (fderiv ℝ ((latFam K W D.KJ D.CQ L).τ t) y (ιe (L.YP N) e v')) 0 := fun y hy v v' hv hv0 => by
    have h1 : DifferentiableAt ℝ ((latFam K W D.KJ D.CQ L).τ t) y :=
      ((hT.smooth t).contDiffAt (Metric.isOpen_ball.mem_nhds hy)).differentiableAt (by simp)
    have h2 : HasDerivAt (fun s => y + ιe (L.YP N) e (v s)) (ιe (L.YP N) e v') 0 :=
      ((ιe (L.YP N) e : Lie N →L[ℝ] L.ZP N).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hv).const_add y
    exact h1.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h2 (by rw [hv0, map_zero, add_zero])
  have hX : HasDerivAt (fun s : ℝ => s • X) X 0 := by simpa using (hasDerivAt_id (0 : ℝ)).smul_const X
  refine (hd z hz _ _ hX (zero_smul ℝ X)).unique ((hd z' hz' u u' hu hu0).congr_of_eventuallyEq ?_)
  filter_upwards [hev] with s hs
  refine latFam_τ_congr t hs ?_
  simp only [Prod.snd_add, ιe_apply, add_zero]
  exact hB

/-- **The gradient at `(0,(a,B))` vanishes if and only if the one at `(a,(0,B))` does.** -/
theorem grad_zero_iff {a : FE L.Fr (Lie N)} {B : lp (fun _ : Link Rc => Lie N) ∞} (ha : ‖a‖ < c₁ / 4)
    (hz : ((0, (a, B)) : L.ZP N) ∈ Metric.ball 0 D.ρ) (hz' : ((a, (0, B)) : L.ZP N) ∈ Metric.ball 0 D.ρ) :
    (∀ e, (latFam K W D.KJ D.CQ L).gradAt e (0, (a, B)) = 0) ↔
      ∀ e, (latFam K W D.KJ D.CQ L).gradAt e (a, (0, B)) = 0 := by
  have hc := h.c₁_pos
  have ha' : ∀ e, ‖a e‖ < c₁ / 4 := fun e => (lp.norm_apply_le_norm ENNReal.top_ne_zero a e).trans_lt ha
  have h00 : ∀ e : L.Fr, (0 : FE L.Fr (Lie N)) e = 0 := fun _ => rfl
  constructor
  · intro hg e
    refine ext_inner_right ℝ fun X => ?_
    have h0 : ‖((0 : Lie N), a e)‖ < c₁ / 4 := by rw [Prod.norm_mk, norm_zero]; exact max_lt (by linarith) (ha' e)
    obtain ⟨h1, h2⟩ := lam_curve h h0 (p := fun s : ℝ => (a e + s • X, 0)) (by fun_prop) (by
      simp only [zero_smul, add_zero, Prod.norm_mk, norm_zero]; exact max_lt (ha' e) (by linarith))
    have h3 : h.lam ((0 : Lie N), a e) (a e + (0 : ℝ) • X, 0) = 0 := by
      have := h.exp_lam h0 (p := (a e, 0)) (by rw [Prod.norm_mk, norm_zero]; exact max_lt (ha' e) (by linarith))
      rw [zero_smul, add_zero]
      have e1 : lamSU ((0 : Lie N), a e) (a e, 0) = lamSU ((0 : Lie N), a e) (0, a e) := by
        have i1 := lamSU_mul ((0 : Lie N), a e) (a e, 0)
        have i2 := lamSU_mul ((0 : Lie N), a e) (0, a e)
        simp only [YMFlow.Lib.SUChart.expSU_zero', one_mul, mul_one] at i1 i2
        exact mul_right_cancel (i1.trans i2.symm)
      have e2 := h.lam_self ((0 : Lie N), a e)
      unfold SUFacts.lam at e2 ⊢
      rw [e1, e2]
    rw [grad_change hz' hz rfl e X h1.hasDerivAt h3, hg e, inner_zero_left, inner_zero_left]
    filter_upwards [h2] with s hs
    refine UZ_move e _ _ (fun e' _ => ?_) ?_
    · simp only [h00, YMFlow.Lib.SUChart.expSU_zero', one_mul, mul_one]
    · simp only [h00, YMFlow.Lib.SUChart.expSU_zero', one_mul, mul_one, zero_add] at hs ⊢
      exact hs.symm
  · intro hg e
    refine ext_inner_right ℝ fun X => ?_
    have h0 : ‖((0 : Lie N), (0 : Lie N))‖ < c₁ / 4 := by simpa using hc
    obtain ⟨h1, h2⟩ := lam_curve h h0 (p := fun s : ℝ => (s • X, a e)) (by fun_prop) (by
      simp only [zero_smul, Prod.norm_mk, norm_zero]; exact max_lt (by linarith) (ha' e))
    have h3 : h.lam ((0 : Lie N), (0 : Lie N)) ((0 : ℝ) • X, a e) = a e := by
      rw [zero_smul]
      have i1 := lamSU_mul ((0 : Lie N), (0 : Lie N)) (0, a e)
      simp only [YMFlow.Lib.SUChart.expSU_zero', one_mul, mul_one] at i1
      have hl : absSU (expSU (a e)) < c₁ := (h.exp _).trans_lt ((ha' e).trans (by linarith))
      unfold SUFacts.lam
      rw [i1, h.Lg_eq hl, h.log_exp ((ha' e).trans (by linarith))]
    rw [grad_change hz hz' rfl e X (h1.hasDerivAt.sub_const (a e)) (by rw [h3, sub_self]), hg e,
      inner_zero_left, inner_zero_left]
    filter_upwards [h2] with s hs
    refine UZ_move e _ _ (fun e' _ => ?_) ?_
    · simp only [h00, YMFlow.Lib.SUChart.expSU_zero', one_mul, mul_one]
    · simp only [h00, YMFlow.Lib.SUChart.expSU_zero', mul_one, zero_add, add_sub_cancel] at hs ⊢
      exact hs.symm

end YMFlow.Lib.Critical

namespace YMFlow.Lib.Critical

open scoped ENNReal Topology
open Filter
variable {N : ℕ} {ε : ℝ} {c₁ : ℝ} {R Rc : Type} [CommRing R] [CommRing Rc] [DecidableEq R] {c : ℝ} {Cj : ℕ → ℝ}
  {K : Construction N ε} {W : LocalTerms N c Cj} {h : SUFacts N c₁}
variable {D : JetC K h} {L : Lat R Rc} {η CG cM : ℝ} {M Γ : L.Fr → L.Fr → ℝ}

theorem dx_gAB {z : FE L.Fr (Lie N) × lp (fun _ : Link Rc => Lie N) ∞} (hz : z ∈ Metric.ball 0 D.ρ) :
    dx (gAB K W D L) z = dx (latFam K W D.KJ D.CQ L).grad (L.emb N z) := by
  have hT := latFam_good K W D L
  have h1 : DifferentiableAt ℝ (latFam K W D.KJ D.CQ L).grad (L.emb N z) :=
    (hT.grad_smooth.1.contDiffAt (Metric.isOpen_ball.mem_nhds (emb_mem hz))).differentiableAt (by simp)
  have h2 : HasFDerivAt (gAB K W D L) ((fderiv ℝ (latFam K W D.KJ D.CQ L).grad (L.emb N z)).comp (L.emb N)) z :=
    h1.hasFDerivAt.comp z (L.emb N).hasFDerivAt
  unfold dx
  rw [h2.fderiv]
  rfl

end YMFlow.Lib.Critical
