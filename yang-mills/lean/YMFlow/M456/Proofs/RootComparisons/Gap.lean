module

public import YMFlow.M1.Statements.Energy
public import YMFlow.Lib.Majorant.Majorant03
public import YMFlow.Lib.Torus.Torus08
public import YMFlow.Lib.Resolvent.Resolvent04
public import YMFlow.M456.Proofs.RootComparisons.Hess
public import YMFlow.Lib.Misc.RR1

/-!
# x.rootcomparisons: the Hessian of `H_m = (H_m - S_m) + S_m`

`S_m` has six derivatives at every field (the torus sum of `W` and the local terms `E_X`); the Hessian
form of `H_m` splits into the forms of `H_m - S_m` and of `S_m`; `H_m - S_m` is gauge invariant, and the
entries of its form at a gauge transform `gU` are bounded by the coordinate derivatives at `U`.
-/

public section

noncomputable section

namespace YMFlow.M456.Proofs.RootComparisons

open YMFlow

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

theorem isCk_S (F : Flow K) (m : ℕ) (hm : F.Def m) : IsCk 6 (F.S m hm) Finset.univ := by
  intro U
  have hW : ContDiffAt ℝ 6 (chart ((F.adm m hm).W.onTorus (L := F.side m)) Finset.univ U) 0 := by
    have h := YMFlow.Lib.Torus.isCk_torusSum (L := F.side m) (F.adm m hm).W U
    have e : (F.adm m hm).W.onTorus (L := F.side m) = torusSum (F.adm m hm).W.a :=
      funext fun V => LocalTerms.onTorus_eq_torusSum _ V
    rw [e]
    exact h.of_le (WithTop.coe_le_coe.mpr le_top)
  have hE : ∀ X, ContDiffAt ℝ 6 (chart ((F.adm m hm).E X) Finset.univ U) 0 := fun X =>
    YMFlow.Lib.Resolvent.isCk_restrict (Finset.subset_univ X) ((F.adm m hm).E_dep X)
      ((F.adm m hm).E_smooth X) U
  have e : chart (F.S m hm) Finset.univ U = fun a => F.βs m *
      (chart ((F.adm m hm).W.onTorus (L := F.side m)) Finset.univ U a -
        (F.adm m hm).W.onTorus (1 : Field (Torus (F.side m)) (SU N))) +
      ∑ X, chart ((F.adm m hm).E X) Finset.univ U a := rfl
  rw [e]
  exact (contDiffAt_const.mul (hW.sub contDiffAt_const)).add (ContDiffAt.sum fun X _ => hE X)

theorem contDiffAt_phi_two {L : ℕ+} {f : Field (Torus L) (SU N) → ℝ} (hf : IsCk 6 f Finset.univ)
    (U : Field (Torus L) (SU N)) : ContDiffAt ℝ 2 (phi f U) 0 :=
  (contDiffAt_phi (k := 6) (by exact_mod_cast hf) U).of_le (by norm_num)

theorem gaugeInv_gap (F : Flow K) (m : ℕ) (hm : F.Def m) (hH : GaugeInv (F.energyAt m hm)) :
    GaugeInv (SmoothEnergy.gap F m hm) := fun g U => by
  simp only [SmoothEnergy.gap, hH g U, YMFlow.Lib.Majorant.gaugeInv_S F m hm g U]

/-- The form of `H_m` is the sum of the forms of `H_m - S_m` and of `S_m`. -/
theorem bilinOf_energy (F : Flow K) (m : ℕ) (hm : F.Def m)
    (hg : IsCk 6 (SmoothEnergy.gap F m hm) Finset.univ) (V : Field (Torus (F.side m)) (SU N))
    (B C : Field (Torus (F.side m)) (Lie N)) :
    bilinOf (vHess (F.energyAt m hm) V) B C =
      bilinOf (vHess (SmoothEnergy.gap F m hm) V) B C + bilinOf (vHess (F.S m hm) V) B C := by
  have e : F.energyAt m hm = fun W => SmoothEnergy.gap F m hm W + F.S m hm W := by
    funext W; simp only [SmoothEnergy.gap]; ring
  have h1 := contDiffAt_phi_two hg V
  have h2 := contDiffAt_phi_two (isCk_S F m hm) V
  have h3 : ContDiffAt ℝ 2 (phi (fun W => SmoothEnergy.gap F m hm W + F.S m hm W) V) 0 :=
    h1.add h2
  rw [e, bilinOf_vHess h3, bilinOf_vHess h1, bilinOf_vHess h2, D2_add h1 h2]
  rfl

theorem abs_inner_ad_le (g : SU N) (c a : LieIdx N) :
    |inner ℝ (lieBasis N c) (adSU g (lieBasis N a))| ≤ 1 := by
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [YMFlow.Lib.SUChart.norm_adSU, (lieBasis N).orthonormal.1 c, (lieBasis N).orthonormal.1 a,
    one_mul]

/-- The entries of the form of a gauge invariant `f` at `gU` are bounded by the coordinate
derivatives at `U`. -/
theorem abs_bilin_gauge_le {L : ℕ+} {f : Field (Torus L) (SU N) → ℝ} (hG : GaugeInv f)
    (hf : ∀ U, ContDiffAt ℝ 2 (phi f U) 0) (g : Gauge (Torus L) N) (U : Field (Torus L) (SU N))
    (e e' : Link (Torus L)) (a b : LieIdx N) :
    |bilinOf (vHess f (gaugeAct g U)) (basisAt (e, a)) (basisAt (e', b))| ≤
      ∑ c, ∑ d, |iteratedFDeriv ℝ 2 (fun A : Field (Torus L) (Lie N) => f (expMul A U)) 0
        (fun i => atLink (![e, e'] i) (lieBasis N (![c, d] i)))| := by
  rw [bilinOf_vHess (hf _)]
  have hb : ∀ (x : Link (Torus L)) (y : LieIdx N), basisAt (x, y) = atLink x (lieBasis N y) :=
    fun _ _ => rfl
  rw [hb, hb, D2_gauge hG g (hf U), YMFlow.Lib.SUChart.adF_atLink, YMFlow.Lib.SUChart.adF_atLink,
    YMFlow.Lib.Misc.atLink_expand e, YMFlow.Lib.Misc.atLink_expand e']
  refine (abs_D2_sum_le _ _ _ _ _ (fun c => abs_inner_ad_le _ c a)
    (fun d => abs_inner_ad_le _ d b)).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  congr 2
  funext i
  fin_cases i <;> rfl

end YMFlow.M456.Proofs.RootComparisons
