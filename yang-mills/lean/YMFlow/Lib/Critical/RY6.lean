module

public import YMFlow.Lib.Torus.Torus08
public import YMFlow.Lib.OneStep.OneStep01
public import YMFlow.Lib.Series.Series01
public import YMFlow.Lib.Misc.Misc16
public import YMFlow.Lib.Series.Series02
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import YMFlow.Lib.Torus.Torus06
public import YMFlow.Paper.Defs.AppBGraph2
public import YMFlow.Lib.Ward.Ward06
public import YMFlow.Lib.Misc.Misc05
public import YMFlow.M2.Statements.OneLoop
public import YMFlow.Lib.LatticeSym.LatticeSym02
public import YMFlow.Lib.Graphs.Graphs05
public import YMFlow.Lib.SUChart.SUChart07
public import YMFlow.Lib.Taylor.Taylor21
public import YMFlow.Lib.SUChart.SUChart04
public import YMFlow.Lib.SUChart.SUChart05
public import YMFlow.Lib.Poly.Poly02
public import YMFlow.Lib.Critical.Critical01
public import YMFlow.Paper.Defs.AppBGraph
public import YMFlow.Lib.Laplace.RQ12
public import YMFlow.Lib.Graphs.Graphs01
public import YMFlow.Lib.Misc.Misc14
public import YMFlow.Lib.Taylor.Taylor29
public import YMFlow.Lib.Taylor.Taylor26
public import YMFlow.Lib.Critical.Critical03
public import YMFlow.Lib.Taylor.Taylor13
public import YMFlow.Paper.Defs.S11Crit
public import YMFlow.Lib.Taylor.Taylor08
public import YMFlow.M1.Defs.GaussPoly
public import YMFlow.M1.Defs.Derivs
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import YMFlow.Lib.LatticeSym.LatticeSym01
public import YMFlow.Lib.Ward.RL1
public import YMFlow.M1.Defs.Event
public import YMFlow.Lib.Critical.Critical05
public import YMFlow.Lib.Resolvent.Resolvent03
public import YMFlow.Lib.SUChart.SUChart06
public import YMFlow.Lib.Laplace.RQ8
public import YMFlow.M2.Statements.Heat
public import YMFlow.Lib.Torus.Torus03
public import YMFlow.Lib.LatticeSym.LatticeSym03
public import YMFlow.Lib.Laplace.Laplace03
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Algebra.Order.Antidiag.Finsupp
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import YMFlow.Lib.Haar.RJ1
public import YMFlow.Lib.Critical.Critical07
public import YMFlow.Lib.SUChart.PJ1
public import YMFlow.Lib.SUChart.RJ1
public import YMFlow.Lib.Torus.Torus01
public import YMFlow.Lib.Taylor.Taylor07
public import YMFlow.M3.Statements.Joint.FieldEnergyS
public import YMFlow.M3.Statements.Frames
public import YMFlow.M2.Statements.Flow
public import YMFlow.Lib.Resolvent.Resolvent06
public import YMFlow.Lib.OneStep.OneStep12
public import YMFlow.Lib.Misc.RR1
public import YMFlow.Lib.Laplace.Laplace01
public import YMFlow.Lib.Gaussian.Gaussian06
public import YMFlow.Lib.Misc.Misc19
public import YMFlow.Lib.SUChart.SUChart08
public import YMFlow.Lib.Taylor.Taylor17
public import YMFlow.Lib.Critical.RY5

/-!
# YMFlow.Lib.Critical.RY6

Library subject `Critical`: shared declarations and the proof
declarations they need, copied here unchanged except for their names. Sources:

- `YMFlow.M3.Proofs.FieldEnergyS.CritH`
- `YMFlow.M3.Proofs.FieldEnergyS.PhiA1`
- `YMFlow.M3.Proofs.FieldEnergyS.SmB`
- `YMFlow.M3.Proofs.FieldEnergyS.SymE`
- `YMFlow.M3.Proofs.FieldEnergyS.Asm`
-/

@[expose] public section

noncomputable section

-- from `YMFlow.M3.Proofs.FieldEnergyS.CritH`
section

open Filter Topology
open scoped Classical

namespace YMFlow.Lib.Critical
variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

/-- A positive matrix on the free coordinates is invertible. -/
theorem HessGeT.mul_inv {b : ℕ} {L : ℕ+} {H : Matrix (FreeLinkT b L N) (FreeLinkT b L N) ℝ} {cH : ℝ} (hc : 0 < cH)
    (h : M2.HessGeT H cH) : H * H⁻¹ = 1 := by
  refine Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.mulVec_injective_iff_isUnit.1 ?_))
  refine (injective_iff_map_eq_zero (Matrix.mulVecLin H)).2 fun a ha => ?_
  have ha' : ∀ p, ∑ p', H p p' * a p' = 0 := fun p => congrFun ha p
  have h1 := h a
  have h2 : ∑ p, ∑ p', a p * H p p' * a p' = 0 := Finset.sum_eq_zero fun p _ => by
    rw [← mul_zero (a p), ← ha' p, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p' _ => by ring
  rw [h2] at h1
  have h3 : 0 ≤ ∑ p, a p ^ 2 := Finset.sum_nonneg fun p _ => sq_nonneg _
  have h4 : ∑ p, a p ^ 2 = 0 := le_antisymm (by by_contra hh; push Not at hh; nlinarith [mul_pos hc hh]) h3
  funext p
  exact pow_eq_zero_iff (n := 2) two_ne_zero |>.1 ((Finset.sum_eq_zero_iff_of_nonneg fun p _ => sq_nonneg (a p)).1 h4 p
    (Finset.mem_univ p))

/-- The two labels of an entry. -/
def two {R : Type} (i j : Link R × LieIdx N) : Fin 2 → Link R × LieIdx N := ![i, j]

variable {K : Construction N ε} {W0 : LocalAction N c Cj} {r r' : ℝ} {Lc : ℕ → ℕ+}
  {UZ : Field ℤ (SU N) → Field ℤ (SU N)} {CZ LZ : Field ℤ (SU N) → FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ}
  {UT : ∀ m, Field (Torus (Lc m)) (SU N) → Field (Torus (fS K Lc m)) (SU N)} {c₁ C₁ C₂ : ℕ → ℝ}

/-- The second derivative of `Φ` along the critical fields. -/
def vPhi (K : Construction N ε) (W0 : LocalAction N c Cj) {Lc : ℕ → ℕ+}
    (UT : ∀ m, Field (Torus (Lc m)) (SU N) → Field (Torus (fS K Lc m)) (SU N))
    (A : ∀ m, Field (Torus (Lc m)) (Lie N)) (d : ℕ) (m : ℕ) (s : ℝ) (is : Fin d → FLabT (fS K Lc m) N) : ℝ :=
  dirDeriv (fun B => torusPhi K W0 (expMul B (expField (gam K UT A m s))) (expField (s • A m))) 0 (lk is) (bs is)

/-- Its coefficients, extended by zero off the free labels. -/
def hJ (K : Construction N ε) (W0 : LocalAction N c Cj) {Lc : ℕ → ℕ+}
    (UT : ∀ m, Field (Torus (Lc m)) (SU N) → Field (Torus (fS K Lc m)) (SU N))
    (A : ∀ m, Field (Torus (Lc m)) (Lie N)) (m n : ℕ) (i j : FLabT (fS K Lc m) N) : ℝ :=
  if ¬ inTreeT K.b i.1 ∧ ¬ inTreeT K.b j.1 then taylorCoeff n fun s => vPhi K W0 UT A 2 m s (two i j) else 0

/-- The limit of the coefficients. -/
def hZJ (K : Construction N ε) (W0 : LocalAction N c Cj) (v u : ℕ → FLab N → ℝ) (n : ℕ) (i j : FLab N) : ℝ :=
  if ¬ inTree K.b i.1 ∧ ¬ inTree K.b j.1 then phiZ K W0 v u n (two i j) else 0

/-- The identity on the free labels. -/
def oneF {R : Type} (tr : Link R → Prop) (n : ℕ) (i j : Link R × LieIdx N) : ℝ :=
  if n = 0 ∧ i = j ∧ ¬ tr i.1 then 1 else 0

variable (h : CSeq K W0 r r' Lc UZ CZ LZ UT c₁ C₁ C₂) {A : ∀ m, Field (Torus (Lc m)) (Lie N)} {u : FLab N → ℝ}
  {θ μ κ a : ℝ}
include h

/-- **The vertices of `Φ` along a coarse line.** -/
theorem CSeq.phi_vertex (H : HaarChart N) (hA : CLine h.hL θ A u) (hθ : 0 < θ) (ha : 2 * θ ≤ a)
    (hc : ∀ n ≤ 2, 2 * a ≤ c₁ n) {d : ℕ} (hd : 0 < d) (hμ : 8 * θ ≤ μ) (hκ : 4 * μ < κ) (hcd : μ + κ * d ≤ c / 2) :
    VGood (d := d) h.hLf μ (κ / (4 * d)) (vPhi K W0 UT A d) (phiZ K W0 (lnJ u) (ulim UZ u)) := by
  have p := h.fpath H hA hθ ha hc
  have q : FPath h.hL θ 4 (fun m (s : ℝ) => s • A m) (lnJ u) := by
    refine ⟨Eventually.of_forall fun m => line_smooth _, Eventually.of_forall fun m => by simp, ?_, hA.UCvg⟩
    obtain ⟨D, hD, hb⟩ := hA.UDec
    refine ⟨D, hD, hb.mono fun m hm n hn ℓ => (hm n hn ℓ).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hD)⟩
    exact mul_le_mul_of_nonneg_right (by linarith) ((fSys N h.hL).nT_nonneg m ℓ)
  exact phi_good H W0 (fS_cp (K := K) (Lc := Lc)) hd p q hθ.le (by norm_num) (by linarith) hκ hcd

/-- The coefficients of the second derivative as a family of kernels. -/
theorem CSeq.hJ_both (H : HaarChart N) (hA : CLine h.hL θ A u) (hθ : 0 < θ) (ha : 2 * θ ≤ a)
    (hc : ∀ n ≤ 2, 2 * a ≤ c₁ n) (hκ : 32 * θ < κ) (hcd : 8 * θ + κ * 2 ≤ c / 2) {a' : ℝ} (ha' : a' ≤ κ / 4 + 8 * θ) :
    Dec (fSys N h.hLf) (fSys N h.hLf) a' θ 16 (hJ K W0 UT A) ∧
      Cvg (fSys N h.hLf) (fSys N h.hLf) (hJ K W0 UT A) (hZJ K W0 (lnJ u) (ulim UZ u)) := by
  have hv := h.phi_vertex H hA hθ ha hc (d := 2) (by norm_num) (μ := 8 * θ) (κ := κ) le_rfl (by linarith)
    (by exact_mod_cast hcd)
  have hp : ∀ m (e : Link ℤ), inTreeT K.b (projLink (fS K Lc m) e) ↔ inTree K.b e := fun m e =>
    YMFlow.Lib.Graphs.inTreeT_projLink_iff (b := K.b) (Dvd.intro _ rfl) e
  refine ⟨?_, fun n hn i j => ?_⟩
  · choose! D hD hb using hv.vb
    refine ⟨D 0 + D 1 + D 2, by linarith [hD 0 (by norm_num), hD 1 (by norm_num), hD 2 (by norm_num)], ?_⟩
    filter_upwards [hb 0 (by norm_num), hb 1 (by norm_num), hb 2 le_rfl] with m h0 h1 h2 n hn i j
    have hD0 := hD 0 (by norm_num); have hD1 := hD 1 (by norm_num); have hD2 := hD 2 le_rfl
    have hw := wE_pos a' θ 16 ((fSys N h.hLf).nT m i) (dT (fSys N h.hLf) (fSys N h.hLf) m i j)
    unfold hJ
    split_ifs with hf
    swap
    · rw [abs_zero]; positivity
    have hE : Real.exp (8 * θ * vpT (two i j)) * Real.exp (-(κ / (4 * (2 : ℕ)) * vlT (two i j))) ≤
        wE a' θ 16 ((fSys N h.hLf).nT m i) (dT (fSys N h.hLf) (fSys N h.hLf) m i j) := by
      have e1 : vpT (two i j) = (fSys N h.hLf).nT m i + (fSys N h.hLf).nT m j := by
        unfold vpT; rw [Fin.sum_univ_two]; rfl
      have e2 : vlT (two i j) = 2 * dT (fSys N h.hLf) (fSys N h.hLf) m i j := by
        have h3 := dT_comm (fSys N h.hLf) (fSys N h.hLf) m j i
        have h4 : vlT (two i j) = ((pdist i.1.1 i.1.1 : ℕ) : ℝ) + dT (fSys N h.hLf) (fSys N h.hLf) m i j +
            (dT (fSys N h.hLf) (fSys N h.hLf) m j i + ((pdist j.1.1 j.1.1 : ℕ) : ℝ)) := by
          unfold vlT; simp only [Fin.sum_univ_two]; rfl
        rw [h4, h3, YMFlow.Lib.Poly.pdist_self', YMFlow.Lib.Poly.pdist_self', Nat.cast_zero]; ring
      have h5 := nT_le_add (fSys N h.hLf) (fSys N h.hLf) m i j
      have h6 := dT_nonneg (fSys N h.hLf) (fSys N h.hLf) m i j
      have h7 := (fSys N h.hLf).nT_nonneg m i
      rw [e1, e2]
      unfold wE
      rw [← Real.exp_add, Real.exp_le_exp]
      push_cast
      have h8 := mul_le_mul_of_nonneg_left h5 (by linarith : 0 ≤ 8 * θ)
      have h9 := mul_le_mul_of_nonneg_right ha' h6
      nlinarith
    have hk : |taylorCoeff n fun s => vPhi K W0 UT A 2 m s (two i j)| ≤ (D 0 + D 1 + D 2) *
        (Real.exp (8 * θ * vpT (two i j)) * Real.exp (-(κ / (4 * (2 : ℕ)) * vlT (two i j)))) := by
      have hx : 0 ≤ Real.exp (8 * θ * vpT (two i j)) * Real.exp (-(κ / (4 * (2 : ℕ)) * vlT (two i j))) := by positivity
      have hn' : |taylorCoeff n fun s => vPhi K W0 UT A 2 m s (two i j)| ≤ D n *
          (Real.exp (8 * θ * vpT (two i j)) * Real.exp (-(κ / (4 * (2 : ℕ)) * vlT (two i j)))) := by
        rw [← mul_assoc]
        interval_cases n
        · exact h0 _
        · exact h1 _
        · exact h2 _
      refine hn'.trans (mul_le_mul_of_nonneg_right ?_ hx)
      interval_cases n <;> linarith
    exact hk.trans (mul_le_mul_of_nonneg_left hE (by positivity))
  · unfold hJ hZJ
    have e1 : ∀ m, (¬ inTreeT K.b ((fSys N h.hLf).pr m i).1 ∧ ¬ inTreeT K.b ((fSys N h.hLf).pr m j).1) ↔
        (¬ inTree K.b i.1 ∧ ¬ inTree K.b j.1) := fun m => and_congr (not_congr (hp m i.1)) (not_congr (hp m j.1))
    simp only [e1]
    split_ifs
    · refine (hv.lim n hn (two i j)).congr fun m => ?_
      have e2 : (fun r => (fSys N h.hLf).pr m (two i j r)) = two ((fSys N h.hLf).pr m i) ((fSys N h.hLf).pr m j) := by
        funext r; fin_cases r <;> rfl
      rw [e2]
    · exact tendsto_const_nhds

/-- On the tori, `𝒞⁻¹𝒞 = 1` along a coarse line. -/
theorem CSeq.hJ_tF (hv : ∀ᶠ m in atTop, ∀ is, ContDiffAt ℝ 2 (fun s => vPhi K W0 UT A 2 m s is) 0) {cH : ℝ} (hcH : 0 < cH)
    (hpos : ∀ m V, (∀ f, absSU (V f) ≤ r') → M2.HessGeT (critHessT K W0 V (UT m V)) cH) :
    ∀ᶠ m in atTop, ∀ n ≤ 2, ∀ i k : FLabT (fS K Lc m) N,
      cv (hJ K W0 UT A m) (CJ (tF K W0 UT) A m) n i k = oneF (inTreeT K.b) n i k := by
  filter_upwards [hv] with m hv n hn i k
  set f : FLabT (fS K Lc m) N → FLabT (fS K Lc m) N → ℝ → ℝ := fun i j s =>
    if ¬ inTreeT K.b i.1 ∧ ¬ inTreeT K.b j.1 then vPhi K W0 UT A 2 m s (two i j) else 0
  have hf : ∀ i j, ContDiffAt ℝ 2 (f i j) 0 := fun i j => by
    by_cases hh : ¬ inTreeT K.b i.1 ∧ ¬ inTreeT K.b j.1
    · simp only [f, if_pos hh]; exact hv _
    · simp only [f, if_neg hh]; exact contDiffAt_const
  have hg : ∀ i j, ContDiffAt ℝ 2 (fun s : ℝ => tF K W0 UT m i j (s • A m)) 0 := fun i j =>
    ContDiffAt.comp (g := tF K W0 UT m i j) (0 : ℝ) (by simpa using h.tF_smooth m i j) (line_smooth _)
  have e1 : hJ K W0 UT A m = fun n i j => taylorCoeff n (f i j) := by
    funext n i j
    unfold hJ
    by_cases hh : ¬ inTreeT K.b i.1 ∧ ¬ inTreeT K.b j.1
    · simp only [f, if_pos hh]
    · simp only [f, if_neg hh]; exact (YMFlow.Lib.Taylor.taylorCoeff_zero_fun n).symm
  rw [e1]
  refine Eq.trans (tc_cv (f := f) (g := fun j k s => tF K W0 UT m j k (s • A m)) hf hg hn i k).symm ?_
  have e2 : (fun s => ∑' j, f i j s * tF K W0 UT m j k (s • A m)) =ᶠ[𝓝 0] fun _ => oneF (inTreeT K.b) 0 i k := by
    filter_upwards [h.gam_exp A m, h.near_one m (A m)] with s hs hV
    rw [tsum_fintype]
    by_cases hi : inTreeT K.b i.1
    · rw [Finset.sum_eq_zero fun j _ => by simp only [f]; rw [if_neg fun x => x.1 hi, zero_mul]]
      unfold oneF; rw [if_neg fun x => x.2.2 hi]
    by_cases hk : inTreeT K.b k.1
    · rw [Finset.sum_eq_zero fun j _ => by rw [tF_not m j k fun x => x.2 hk, mul_zero]]
      unfold oneF; rw [if_neg fun x => hi (by rw [x.2.1]; exact hk)]
    have hM := congrFun (congrFun (HessGeT.mul_inv hcH (hpos m _ hV)) ⟨i, hi⟩) ⟨k, hk⟩
    rw [Matrix.mul_apply] at hM
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ fun j : FLabT (fS K Lc m) N => ¬ inTreeT K.b j.1]
    rw [Finset.sum_eq_zero (s := Finset.univ.filter fun j : FLabT (fS K Lc m) N => ¬ ¬ inTreeT K.b j.1) fun j hj => by
      simp only [f]; rw [if_neg fun x => (Finset.mem_filter.1 hj).2 x.2, zero_mul], add_zero,
      ← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ]
    refine Eq.trans ?_ (hM.trans ?_)
    · refine Finset.sum_congr rfl fun j _ => ?_
      simp only [f]
      rw [if_pos ⟨hi, j.2⟩, tF_free m j.1 k ⟨j.2, hk⟩]
      unfold vPhi critHessT CfieldT
      rw [hs]
      congr 2
      · funext r; fin_cases r <;> rfl
      · funext r; fin_cases r <;> rfl
    · unfold oneF
      rw [Matrix.one_apply]
      simp [hi]
  have e3 : taylorCoeff n (fun _ : ℝ => oneF (inTreeT K.b) 0 i k) = oneF (inTreeT K.b) n i k := by
    unfold taylorCoeff oneF
    rw [iteratedDeriv_const]
    by_cases hn0 : n = 0
    · subst hn0; simp
    · simp [hn0]
  rw [← e3]
  unfold taylorCoeff
  rw [e2.iteratedDeriv_eq n]

end YMFlow.Lib.Critical

end

-- from `YMFlow.M3.Proofs.FieldEnergyS.PhiA1`
section

open Filter Topology
open scoped Classical

namespace YMFlow.Lib.Critical
open YMFlow.Lib.Taylor (phiT rB aT XB gρ Gc)

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

theorem cellZ_coarseZ {b : ℕ} (hb : 0 < b) (y : Pt ℤ) : M2.cellZ b (coarseZ b y) = y := by
  funext i
  exact Int.mul_ediv_cancel_left _ (by exact_mod_cast hb.ne')

/-- A coarse term near `t = 0` is a value of `phR`. -/
theorem rTerm_phR (H : HaarChart N) (K : Construction N ε) (X : Lie N) {d : ℕ} (es : Fin d → Link ℤ) (Ys : Fin d → Lie N)
    (f : Link ℤ) : (fun t => rTerm K (magField X t) (magTilde K.b X t) es Ys f) =ᶠ[𝓝 0] fun t : ℝ =>
      phR K f.2 (βd (XB K) (coarseZ K.b f.1) es Ys) (t • ((magA1 X f, rB (XB K) (coarseZ K.b f.1) (aT K.b X)) : Lie N × XL K)) := by
  obtain ⟨δ, C, hδ, -, hR⟩ := rho_consts H K d
  set w : Lie N × XL K := (magA1 X f, rB (XB K) (coarseZ K.b f.1) (aT K.b X))
  have hw : Tendsto (fun t : ℝ => ‖t • w‖) (𝓝 0) (𝓝 0) := by simpa using (tendsto_line w).norm
  filter_upwards [hw.eventually (gt_mem_nhds hδ)] with t ht
  have h1 : ContDiffAt ℝ d (rhoG K f.2) (t • magA1 X f, ((0 : XL K), t • rB (XB K) (coarseZ K.b f.1) (aT K.b X))) :=
    (hR f.2 (t • w) ht).1
  have h2 : ContDiffAt ℝ d (Gc (gρ K (expSU (t • magA1 X f)) f.2) (XB K) (translate (coarseZ K.b f.1) 1))
      ((0 : XL K), rB (XB K) (coarseZ K.b f.1) (t • aT K.b X)) := by
    have h3 := h1.comp ((0 : XL K), t • rB (XB K) (coarseZ K.b f.1) (aT K.b X))
      ((contDiffAt_const (c := t • magA1 X f)).prodMk contDiffAt_id)
    exact h3
  have e1 : magField X t f = expSU (t • magA1 X f) := YMFlow.Lib.Taylor.magField_eq_expMul X t f
  unfold rTerm
  rw [YMFlow.Lib.Taylor.magTilde_eq, e1, dterm_eq_phiT _ _ (YMFlow.Lib.Taylor.dep_gρ K _ f.2) _ _ _ es Ys h2,
    YMFlow.Lib.Taylor.rB_smul]
  exact iter_slice (g := rhoG K f.2) h1 _

/-- The limit of one coarse term. -/
theorem rZ_A1 (H : HaarChart N) (K : Construction N ε) (X : Lie N) {n : ℕ} (hn : n ≤ 2) {d : ℕ} (is : Fin d → FLab N)
    (f : Link ℤ) : rZ K (uA (magA1 X)) (uA (aT K.b X)) n is (coarseZ K.b f.1) f.2 =
      taylorCoeff n fun t => rTerm K (magField X t) (magTilde K.b X t) (lk is) (bs is) f := by
  have hb : 0 < K.b := lt_of_lt_of_le (by norm_num) K.three_le_b
  obtain ⟨δ, C, hδ, -, hR⟩ := rho_consts H K d
  have hc : InCoarseZ K.b (coarseZ K.b f.1) := fun i => ⟨f.1 i, rfl⟩
  unfold rZ
  rw [if_pos hc, YMFlow.Lib.Misc.taylorCoeff_congr (rTerm_phR H K X (lk is) (bs is) f) n]
  refine chJ_line ((hR f.2 0 (by simpa using hδ)).2 _ 2 le_rfl).1 ?_ ?_ hn
  · rw [pZ_uA, pZ_uA, if_pos rfl, if_pos rfl, cellZ_coarseZ hb]
  · rw [pZ_uA, pZ_uA, if_neg (by norm_num), if_neg (by norm_num)]; rfl

/-- The coarse terms which do not see the links of the labels. -/
theorem tc_rTerm_zero (K : Construction N ε) (X : Lie N) (n : ℕ) {d : ℕ} [NeZero d] (es : Fin d → Link ℤ) (Ys : Fin d → Lie N)
    {f : Link ℤ} (hf : f ∉ FU K es) : taylorCoeff n (fun t => rTerm K (magField X t) (magTilde K.b X t) es Ys f) = 0 := by
  have h := abs_tc_rTerm_le K X es Ys f n
  set r₀ : Fin d := ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩
  have hz : ∏ r, ‖βv K es Ys f r‖ = 0 := by
    refine Finset.prod_eq_zero (Finset.mem_univ r₀) ?_
    simp only [βv, βd]
    rw [YMFlow.Lib.Taylor.rv_SB_eq_zero K (es r₀) f (Ys r₀) fun h => hf (Finset.mem_biUnion.2 ⟨r₀, Finset.mem_univ _, h⟩)]
    simp
  rw [hz, mul_zero, zero_mul, mul_zero] at h
  exact abs_nonpos_iff.1 h

/-- **The vertices of `Φ` at `(A^{(1)}, Ã^{(1)})`.** -/
theorem phi_A1 (H : HaarChart N) (K : Construction N ε) (W0 : LocalAction N c Cj) {X : Lie N} (hX : ‖X‖ = 1) {n : ℕ}
    (hn : n ≤ 2) {d : ℕ} [NeZero d] (is : Fin d → FLab N) :
    phiZ K W0 (uA (magA1 X)) (uA (aT K.b X)) n is = taylorCoeff n (phiD K W0 X (lk is) (bs is)) := by
  have hb : 0 < K.b := lt_of_lt_of_le (by norm_num) K.three_le_b
  unfold phiZ
  rw [act_A1 K hX _ hn, tc_phi_eq K W0 X hX]
  congr 1
  set ι : Link ℤ → Pt ℤ × Dir := fun f => (coarseZ K.b f.1, f.2)
  have hι : Function.Injective ι := fun f g h => by
    have h1 : coarseZ K.b f.1 = coarseZ K.b g.1 := (Prod.ext_iff.1 h).1
    have h2 : (ι f).2 = (ι g).2 := by rw [h]
    refine Prod.ext ?_ h2
    rw [← cellZ_coarseZ hb f.1, h1, cellZ_coarseZ hb]
  rw [← hι.tsum_eq (f := fun q : Pt ℤ × Dir => rZ K (uA (magA1 X)) (uA (aT K.b X)) n is q.1 q.2) ?_]
  · rw [tsum_congr fun f => rZ_A1 H K X hn is f]
    exact tsum_eq_sum fun f hf => tc_rTerm_zero K X n _ _ hf
  · rw [Function.support_subset_iff']
    intro q hq
    refine if_neg fun h => hq ?_
    choose y hy using h
    exact ⟨(y, q.2), Prod.ext (funext fun i => (hy i).symm) rfl⟩

end YMFlow.Lib.Critical

end

-- from `YMFlow.M3.Proofs.FieldEnergyS.SmB`
section

open Filter Topology
open scoped Classical

namespace YMFlow.Lib.Critical
open YMFlow.Lib.Taylor (XB)
open YMFlow.Lib.OneStep (piX)

variable {N : ℕ}

/-! ## Functions of the fine field composed with a smooth map -/

section Comp

end Comp

/-! ## The critical field -/

variable {ε c₀ : ℝ} {Cj : ℕ → ℝ} {T : Type} {TT : ℕ+ → Type} {K : Construction N ε} {W0 : LocalAction N c₀ Cj} {r r' : ℝ}
  {Lc : ℕ → ℕ+} {UZ : Field ℤ (SU N) → Field ℤ (SU N)} {CZ LZ : Field ℤ (SU N) → FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ}
  {UT : ∀ m, Field (Torus (Lc m)) (SU N) → Field (Torus (fS K Lc m)) (SU N)} {c₁ C₁ C₂ : ℕ → ℝ}
  {G : GaugeCond N T TT} {δ c : ℝ} {C : ℕ → ℝ}

/-- `log U_*(exp(B))`. -/
def gB (K : Construction N ε) {Lc : ℕ → ℕ+}
    (UT : ∀ m, Field (Torus (Lc m)) (SU N) → Field (Torus (fS K Lc m)) (SU N)) (m : ℕ) (B : Field (Torus (Lc m)) (Lie N)) :
    Field (Torus (fS K Lc m)) (Lie N) := fun e => logSU (UT m (expField B) e)

variable (h : CSeq K W0 r r' Lc UZ CZ LZ UT c₁ C₁ C₂)
include h

theorem CSeq.gB_smooth (m : ℕ) : ContDiffAt ℝ 2 (gB K UT m) 0 := by
  refine contDiffAt_pi.2 fun e => ?_
  have e1 : (fun B => gB K UT m B e) = fun B => ∑ α, uF K UT m (e, α) B • lieBasis N α := by
    funext B
    exact ((lieBasis N).sum_repr _).symm.trans
      (Finset.sum_congr rfl fun α _ => by rw [OrthonormalBasis.repr_apply_apply]; rfl)
  rw [e1]
  exact ContDiffAt.sum fun α _ => ContDiffAt.fun_smul (h.uT_smooth m (e, α)) contDiffAt_const

theorem CSeq.gB_zero (H : HaarChart N) (m : ℕ) : gB K UT m 0 = 0 := by
  have h1 := h.gam_zero H (fun _ => 0) m
  unfold gam at h1
  rwa [smul_zero] at h1

theorem CSeq.near_B (m : ℕ) : ∀ᶠ B : Field (Torus (Lc m)) (Lie N) in 𝓝 0, ∀ f, absSU (expField B f) ≤ r' := by
  have hN := hN1 K
  refine eventually_all.2 fun f => ?_
  have hc : Tendsto (fun B : Field (Torus (Lc m)) (Lie N) => ‖B f‖) (𝓝 0) (𝓝 0) := by
    have : Continuous fun B : Field (Torus (Lc m)) (Lie N) => ‖B f‖ := by fun_prop
    simpa using this.tendsto 0
  filter_upwards [hc.eventually (gt_mem_nhds h.r'0)] with B hs
  exact (YMFlow.Lib.SUChart.absSU_expSU_le hN _).trans hs.le

theorem CSeq.gB_exp (m : ℕ) : ∀ᶠ B : Field (Torus (Lc m)) (Lie N) in 𝓝 0, expField (gB K UT m B) = UT m (expField B) := by
  filter_upwards [h.near_B m] with B hB
  funext e
  exact h.exp_gam m B hB e

end YMFlow.Lib.Critical

end

-- from `YMFlow.M3.Proofs.FieldEnergyS.SymE`
section

open Filter Topology
open scoped Classical

namespace YMFlow.Lib.Critical
variable {N : ℕ} {ε c₀ : ℝ} {Cj : ℕ → ℝ} {T : Type} {TT : ℕ+ → Type} {K : Construction N ε} {W0 : LocalAction N c₀ Cj}
  {r r' : ℝ} {Lc : ℕ → ℕ+} {UZ : Field ℤ (SU N) → Field ℤ (SU N)}
  {CZ LZ : Field ℤ (SU N) → FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ}
  {UT : ∀ m, Field (Torus (Lc m)) (SU N) → Field (Torus (fS K Lc m)) (SU N)} {c₁ C₁ C₂ : ℕ → ℝ}
  {G : GaugeCond N T TT} {δ c : ℝ} {C : ℕ → ℝ}

/-- The critical point is unique in the region for every small coarse field. -/
def Uniq (K : Construction N ε) (W0 : LocalAction N c₀ Cj) (r r' : ℝ) {Lc : ℕ → ℕ+}
    (UT : ∀ m, Field (Torus (Lc m)) (SU N) → Field (Torus (fS K Lc m)) (SU N)) : Prop :=
  ∀ m, ∀ V : Field (Torus (Lc m)) (SU N), (∀ f, absSU (V f) ≤ r') → ∀ U, IsCriticalT K W0 r V U → U = UT m V

end YMFlow.Lib.Critical

end

-- from `YMFlow.M3.Proofs.FieldEnergyS.Asm`
section

open Filter Topology
open scoped Classical

namespace YMFlow.Lib.Critical
variable {N : ℕ} {ε c₀ : ℝ} {Cj : ℕ → ℝ} {T : Type} {TT : ℕ+ → Type} {K : Construction N ε} {W0 : LocalAction N c₀ Cj}
  {r r' : ℝ} {Lc : ℕ → ℕ+}

/-- **The critical family.** -/
theorem exists_family (hL : Tendsto (fun m => (Lc m : ℕ)) atTop atTop) (hr : 0 < r) (hr' : 0 < r')
    (hlog : ∀ V : SU N, absSU V ≤ r → expSU (logSU V) = V) (h1 : M2.CritField.Body K W0 r r') (h2 : M2.CritCoeff.Body K W0 r r') :
    ∃ (UZ : Field ℤ (SU N) → Field ℤ (SU N)) (CZ LZ : Field ℤ (SU N) → FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ)
      (UT : ∀ m, Field (Torus (Lc m)) (SU N) → Field (Torus (fS K Lc m)) (SU N)) (c₁ C₁ C₂ : ℕ → ℝ),
      CSeq K W0 r r' Lc UZ CZ LZ UT c₁ C₁ C₂ ∧ Uniq K W0 r r' UT ∧ (∀ n, M2.CritCoeff.BoundZ K W0 r r' n (c₁ n) (C₁ n)) ∧
      ∃ cH : ℝ, 0 < cH ∧ ∀ m V, (∀ f, absSU (V f) ≤ r') → M2.HessGeT (critHessT K W0 V (UT m V)) cH := by
  obtain ⟨cH, hcH, hZ, -, hT, -⟩ := h1
  obtain ⟨hLg, hB, hC, -⟩ := h2
  have e1 : ∀ V : Field ℤ (SU N), ∃ (U : Field ℤ (SU N)) (Cc Ll : FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ),
      (∀ f, absSU (V f) ≤ r') → IsCfieldZ K W0 r V U Cc ∧ IsLogCfieldZ K W0 r V U Ll := fun V => by
    by_cases hV : ∀ f, absSU (V f) ≤ r'
    · obtain ⟨⟨U, hU, -⟩, -, -, -, hc⟩ := hZ V hV
      obtain ⟨Cc, hCc⟩ := hc U hU
      obtain ⟨Ll, hLl⟩ := hLg V hV U hU
      exact ⟨U, Cc, Ll, fun _ => ⟨hCc, hLl⟩⟩
    · exact ⟨1, 0, 0, fun h => absurd h hV⟩
  choose UZ CZ LZ hfZ using e1
  have e2 : ∀ m, ∀ V : Field (Torus (Lc m)) (SU N), ∃ U : Field (Torus (fS K Lc m)) (SU N), (∀ f, absSU (V f) ≤ r') →
      IsCriticalT K W0 r V U ∧ ∀ U', IsCriticalT K W0 r V U' → U' = U := fun m V => by
    by_cases hV : ∀ f, absSU (V f) ≤ r'
    · obtain ⟨U, hU, hu⟩ := ((hT (Lc m) (fS K Lc m) rfl).1 V hV).1
      exact ⟨U, fun _ => ⟨hU, hu⟩⟩
    · exact ⟨1, fun h => absurd h hV⟩
  choose UT hfT using e2
  choose c₁ C₁ hc₁ hbZ hbT using hB
  choose C₂ hC₂ hcmp using hC
  have h0 : ∀ m (f : Link (Torus (Lc m))), absSU ((1 : Field (Torus (Lc m)) (SU N)) f) ≤ r' := fun m f => by
    rw [Pi.one_apply, YMFlow.Lib.Critical.absSU_one (hN1 K)]; exact hr'.le
  refine ⟨UZ, CZ, LZ, UT, c₁, C₁, C₂, ⟨hL, hr, hr', hlog, fun V hV => hfZ V hV, fun m V hV => (hfT m V hV).1,
    fun m U hU => (hfT m 1 (h0 m)).2 U hU, hc₁, fun n m => hbT n (Lc m) (fS K Lc m) rfl, hC₂, hcmp⟩,
    fun m V hV U hU => (hfT m V hV).2 U hU, hbZ, cH, hcH, fun m V hV => ?_⟩
  exact ((hT (Lc m) (fS K Lc m) rfl).1 V hV).2.2.1 _ (hfT m V hV).1.2.1

/-- A critical point with smaller links is critical in a smaller region. -/
theorem critical_shrink {Lc Lf : ℕ+} {V : Field (Torus Lc) (SU N)} {U : Field (Torus Lf) (SU N)} {c' : ℝ}
    (h : IsCriticalT K W0 r V U) (hU : ∀ e, absSU (U e) ≤ c') : IsCriticalT K W0 c' V U :=
  ⟨h.1, ⟨h.2.1.1, fun e _ => hU e⟩, h.2.2⟩

variable {UZ : Field ℤ (SU N) → Field ℤ (SU N)} {CZ LZ : Field ℤ (SU N) → FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ}
  {UT : ∀ m, Field (Torus (Lc m)) (SU N) → Field (Torus (fS K Lc m)) (SU N)} {c₁ C₁ C₂ : ℕ → ℝ}

/-- `U_*(exp(B))` is small for small `B`. -/
theorem CSeq.small_ev (h : CSeq K W0 r r' Lc UZ CZ LZ UT c₁ C₁ C₂) (H : HaarChart N) (m : ℕ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ B in 𝓝 (0 : Field (Torus (Lc m)) (Lie N)), ∀ e, absSU (UT m (expField B) e) ≤ η := by
  have hc := (h.gB_smooth m).continuousAt
  have e1 : ∀ᶠ B in 𝓝 (0 : Field (Torus (Lc m)) (Lie N)), ‖gB K UT m B‖ < η :=
    hc.norm.eventually (gt_mem_nhds (by beta_reduce; rw [h.gB_zero H, norm_zero]; exact hη))
  filter_upwards [h.gB_exp m, e1] with B b1 b2 e
  rw [← b1]
  exact (YMFlow.Lib.SUChart.absSU_expSU_le (hN1 K) _).trans ((norm_le_pi_norm _ e).trans b2.le)

end YMFlow.Lib.Critical

end
