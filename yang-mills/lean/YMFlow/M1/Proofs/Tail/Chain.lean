module

public import YMFlow.M1.Proofs.Tail.Fill
public import YMFlow.M1.Proofs.Tail.Dist
import YMFlow.Lib.LatticeSym.LatticeSym03
import YMFlow.Lib.Misc.Misc02
public import YMFlow.Lib.Misc.Misc04
import YMFlow.Lib.Misc.Misc07
public import YMFlow.Lib.Misc.Misc09

/-!
# The law given `U_0` (helper of Tail, Steps 2-3)

`chainFrom j U'` is the image of `chainFrom j U` under the change of `U_0` (`chainFrom_map_setBase`);
hence an integral over `chainFrom j U` of a function of the variables attached to `S` depends only on
the links of `U` with initial point in `S` (`lintegral_chainFrom_congr`). The kernel and the mixture
formulas of Statement 2.14, and the locality of the holonomy of `U_m` around a plaquette
(Statement 5.1(i)).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace YMFlow.M1.Tail

open YMFlow

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} (F : Flow K)

/-- Replace `U_0` by `U`. -/
def setBase (U : Field (Torus (F.side 0)) (SU N)) : (j : ℕ) → F.chainSpace j → F.chainSpace j
  | 0, _ => U
  | j + 1, y => (setBase U j y.1, y.2)

theorem measurable_setBase (U : Field (Torus (F.side 0)) (SU N)) :
    ∀ j, Measurable (setBase F U j)
  | 0 => measurable_const
  | j + 1 => ((measurable_setBase U j).comp measurable_fst).prodMk measurable_snd

theorem chainFrom_map_setBase : ∀ (j : ℕ) (U U' : Field (Torus (F.side 0)) (SU N)),
    (F.chainFrom j U).map (setBase F U' j) = F.chainFrom j U'
  | 0, U, U' => Measure.map_dirac' measurable_const U
  | j + 1, U, U' => by
      haveI := Lib.Misc.isProbabilityMeasure_chainFrom F j U
      change ((F.chainFrom j U).prod ((noiseField N (F.side (j + 1)) (F.βs j)).prod
          (omegaLaw (F.side (j + 1))))).map (Prod.map (setBase F U' j) id) =
        (F.chainFrom j U').prod ((noiseField N (F.side (j + 1)) (F.βs j)).prod
          (omegaLaw (F.side (j + 1))))
      rw [← Measure.map_prod_map _ _ (measurable_setBase F U' j) measurable_id,
        chainFrom_map_setBase j U U', Measure.map_id]

theorem chainAgree_setBase (S : Set (Pt (Torus (F.side 0)))) {U U' : Field (Torus (F.side 0)) (SU N)}
    (hUU' : ∀ e : Link (Torus (F.side 0)), e.1 ∈ S → U e = U' e) :
    ∀ (j : ℕ) (y : F.chainSpace j), F.chainBase j y = U → F.chainAgree S j y (setBase F U' j y)
  | 0, y, hy => fun e he => by
      show y e = U' e
      rw [← hUU' e he, ← hy]; rfl
  | j + 1, y, hy => ⟨chainAgree_setBase S hUU' j y.1 hy, fun _ _ => rfl, fun _ _ => rfl⟩

theorem ae_chainBase (j : ℕ) (U : Field (Torus (F.side 0)) (SU N))
    (hind : _root_.YMFlow.Joint.Indep F j (F.chainFrom j U) (Measure.dirac U)) :
    ∀ᵐ y ∂(F.chainFrom j U), F.chainBase j y = U := by
  have h2 : ∀ᵐ v ∂((F.chainFrom j U).map (F.chainCoord j none)), v = U := by
    rw [hind.2.1]
    exact (ae_dirac_iff (measurableSet_eq_fun measurable_id measurable_const)).mpr rfl
  exact ae_of_ae_map (Lib.Misc.measurable_chainCoord F j none).aemeasurable h2

/-- An integral given `U_0 = U` of a function of the variables attached to `S` depends only on the
links of `U` with initial point in `S`. -/
theorem lintegral_chainFrom_congr (j : ℕ) (S : Set (Pt (Torus (F.side 0))))
    (Φ : F.chainSpace j → ℝ≥0∞) (hΦm : Measurable Φ)
    (hΦ : ∀ y y', F.chainAgree S j y y' → Φ y = Φ y') {U U' : Field (Torus (F.side 0)) (SU N)}
    (hind : _root_.YMFlow.Joint.Indep F j (F.chainFrom j U) (Measure.dirac U))
    (hUU' : ∀ e : Link (Torus (F.side 0)), e.1 ∈ S → U e = U' e) :
    ∫⁻ y, Φ y ∂(F.chainFrom j U') = ∫⁻ y, Φ y ∂(F.chainFrom j U) := by
  rw [← chainFrom_map_setBase F j U U', lintegral_map hΦm (measurable_setBase F U' j)]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_chainBase F j U hind] with y hy
  exact (hΦ _ _ (chainAgree_setBase F S hUU' j y hy)).symm

theorem lintegral_kernelFrom0 {m : ℕ} {hm : F.Def m} (hG : _root_.YMFlow.Joint.Given F m hm)
    {G : Field (Torus (F.side m)) (SU N) → ℝ≥0∞} (hGm : Measurable G)
    (U : Field (Torus (F.side 0)) (SU N)) :
    ∫⁻ V, G V ∂(F.kernelFrom0 m hm U) = ∫⁻ y, G (F.chainU m hm y) ∂(F.chainFrom m U) := by
  rw [hG.1 U, lintegral_map hGm (F.measurable_chainU m hm)]

theorem lintegral_law (hJ : _root_.YMFlow.Joint.Stmt N ε K) {m : ℕ} (hm : F.Def m)
    {G : Field (Torus (F.side m)) (SU N) → ℝ≥0∞} (hGm : Measurable G) :
    ∫⁻ V, G V ∂(F.law m hm) = ∫⁻ U, ∫⁻ y, G (F.chainU m hm y) ∂(F.chainFrom m U)
      ∂(wilsonLaw (F.side 0) (F.βs 0)) := by
  have h := (hJ.2 F).1 m hm
  rw [← h.2.2.1, lintegral_map hGm h.2.1]
  exact h.2.2.2.2.2.1 _ (hGm.comp h.2.1)

/-- The holonomy of `U_m` around `q` is a function of the variables attached within
`rad m + b^m` of `ℓ_m q.1`. -/
theorem hol_chainU_local (hloc : _root_.YMFlow.Realise.LocalStmt K) {m : ℕ} (hm : F.Def m)
    (q : Plaq (Torus (F.side m))) (S : Set (Pt (Torus (F.side 0))))
    (hS : ∀ z, pdist z (F.attachPt m q.1) ≤ Lib.Misc.rad K m + K.b ^ m → z ∈ S)
    (y y' : F.chainSpace m) (h : F.chainAgree S m y y') :
    hol (F.chainU m hm y) q = hol (F.chainU m hm y') q := by
  have hlink : ∀ (w : Pt (Torus (F.side m))) (k : Dir), pdist w q.1 ≤ 1 →
      F.chainU m hm y (w, k) = F.chainU m hm y' (w, k) := by
    intro w k hw
    apply hloc.2 F m hm (w, k) y y'
    refine Lib.Misc.chainAgree_mono F (fun z hz => hS z ?_) m y y' h
    have h1 := Lib.LatticeSym.pdist_attachPt F hm w q.1
    have h2 := Lib.LatticeSym.pdist_triangle_Realise z (F.attachPt m w) (F.attachPt m q.1)
    have h3 : K.b ^ m * pdist w q.1 ≤ K.b ^ m := by
      calc K.b ^ m * pdist w q.1 ≤ K.b ^ m * 1 := Nat.mul_le_mul_left _ hw
        _ = K.b ^ m := mul_one _
    show pdist z (F.attachPt m q.1) ≤ Lib.Misc.rad K m + K.b ^ m
    have hz' : pdist z (F.attachPt m w) ≤ Lib.Misc.rad K m := hz
    omega
  have h0 : pdist q.1 q.1 ≤ 1 := by
    have : pdist q.1 q.1 = 0 := by
      unfold pdist
      simp only [sub_self]
      exact le_antisymm (Finset.sup_le fun _ _ => by
        show (ZMod.valMinAbs (0 : Torus (F.side m))).natAbs ≤ 0
        simp) (Nat.zero_le _)
    omega
  unfold hol
  rw [hlink q.1 _ h0, hlink (q.1 + unit q.2.1.1) _ (pdist_add_unit _ _),
    hlink (q.1 + unit q.2.1.2) _ (pdist_add_unit _ _), hlink q.1 q.2.1.2 h0]

end YMFlow.M1.Tail
