module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import YMFlow.Lib.Laplace.Laplace06
public import YMFlow.Lib.LatticeSym.LatticeSym01
public import YMFlow.Lib.LatticeSym.LatticeSym04
public import YMFlow.Lib.Misc.Misc01
public import YMFlow.Lib.Misc.Misc05
public import YMFlow.Lib.Misc.Misc11
public import YMFlow.Lib.Resolvent.Resolvent04
public import YMFlow.Lib.SUChart.SUChart03
public import YMFlow.Lib.SUChart.SUChart04
public import YMFlow.Lib.Series.Series01
public import YMFlow.Lib.Taylor.Taylor04
public import YMFlow.Lib.Taylor.Taylor05
public import YMFlow.Lib.Taylor.Taylor11
public import YMFlow.Lib.Taylor.Taylor15
public import YMFlow.Lib.Taylor.Taylor16
public import YMFlow.Lib.Taylor.Taylor18
public import YMFlow.Lib.Taylor.Taylor19
public import YMFlow.Lib.Taylor.Taylor23
public import YMFlow.Lib.Taylor.Taylor24
public import YMFlow.Lib.Torus.PJ2
public import YMFlow.Lib.Torus.Torus03
public import YMFlow.Defs.Lattice
public import YMFlow.M2.Statements.OneLoop
public import YMFlow.Paper.Defs.AppB

/-!
# YMFlow.Lib.Torus.PJ3

Shared by several M1/M2 lemmas, moved unchanged except for the namespace, `private` and the names of
library lemmas, from:
- `YMFlow.M2.Proofs.Slope.Unif`: `adMat_bound`, `normA_adIdx`, `mN_ad_eq`, `abs_thB_one`, `Kcoarse_row`, `Kcoarse_row_bound`, `Kcoarse_unif`, `norm_tSymbol_le`, `ewave_shift`, `norm_momDeriv_tSymbol_le`
- `YMFlow.M2.Proofs.Slope.Van`: `kbox_norm`, `zero_mem_kbox`, `ord0_of_entries`, `os_fixed`, `forward_bound`, `central_bound`, `dd`, `contDiff_dd`, `hasDerivAt_dd`, `bounded_ball`, `norm_shift_le`, `le_of_forall_gt`, …
-/

@[expose] public section

section

noncomputable section

open scoped ContDiff Topology
open Filter

namespace YMFlow.Lib.Torus

open YMFlow

variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem adMat_bound (N : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ X : Lie N, ‖X‖ = 1 → ∀ α β, |adMat X α β| ≤ B := by
  let L : LieIdx N → LieIdx N → (Lie N →ₗ[ℝ] ℝ) := fun α β =>
    { toFun := fun X => adMat X α β
      map_add' := fun X Y => by
        simp only [YMFlow.Lib.Taylor.adMat_apply, ← inner_add_right]
        congr 1
        apply YMFlow.Lib.SUChart.lie_ext
        simp only [YMFlow.Lib.SUChart.br_mat_HSForm, YMFlow.Lib.SUChart.lie_mat_add, Matrix.add_mul, Matrix.mul_add]
        abel
      map_smul' := fun r X => by
        simp only [YMFlow.Lib.Taylor.adMat_apply, RingHom.id_apply, smul_eq_mul, ← inner_smul_right]
        congr 1
        apply YMFlow.Lib.SUChart.lie_ext
        simp only [YMFlow.Lib.SUChart.br_mat_HSForm, YMFlow.Lib.SUChart.mat_smul, Matrix.smul_mul, Matrix.mul_smul, smul_sub] }
  refine ⟨∑ α, ∑ β, ‖LinearMap.toContinuousLinearMap (L α β)‖,
    by positivity, fun X hX α β => ?_⟩
  have h := (LinearMap.toContinuousLinearMap (L α β)).le_opNorm X
  rw [hX, mul_one, Real.norm_eq_abs] at h
  refine h.trans ?_
  have h1 := Finset.single_le_sum (f := fun β => ‖LinearMap.toContinuousLinearMap (L α β)‖) (s := Finset.univ)
    (fun i _ => norm_nonneg (LinearMap.toContinuousLinearMap (L α i))) (Finset.mem_univ β)
  have h2 := Finset.single_le_sum (f := fun α => ∑ β, ‖LinearMap.toContinuousLinearMap (L α β)‖) (s := Finset.univ)
    (fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg (LinearMap.toContinuousLinearMap (L i j))) (Finset.mem_univ α)
  exact h1.trans h2

/-- The entries of `ad_X` on a coordinate space are bounded uniformly in `X`. -/
theorem normA_adIdx (N : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ X : Lie N, ‖X‖ = 1 → ∀ (ι κ : Type) [Fintype ι] [DecidableEq κ]
    (rest : ι → κ) (lie : ι → LieIdx N), YMFlow.Lib.Taylor.normA (M2.adIdx X rest lie) ≤ Fintype.card ι * (Fintype.card ι * B) := by
  obtain ⟨B, h0, hB⟩ := adMat_bound N
  refine ⟨B, h0, fun X hX ι κ _ _ rest lie => ?_⟩
  unfold YMFlow.Lib.Taylor.normA
  calc ∑ i, ∑ k, |M2.adIdx X rest lie i k| ≤ ∑ _i : ι, ∑ _k : ι, B := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => ?_
        unfold M2.adIdx
        split_ifs
        · exact hB X hX _ _
        · rw [abs_zero]; exact h0
    _ = _ := by simp

theorem mN_ad_eq {ι : Type} [Fintype ι] (A : Matrix ι ι ℝ) : YMFlow.Lib.Misc.mb (A.map ((↑) : ℝ → ℂ)) = YMFlow.Lib.Taylor.normA A := by
  simp [YMFlow.Lib.Misc.mb, YMFlow.Lib.Taylor.normA]

theorem abs_thB_one (l : Link ℤ) : |YMFlow.Lib.Taylor.thB 1 l| ≤ 1 * |(l.1 0 : ℝ)| + 0 := by
  rw [YMFlow.Lib.Taylor.thB_one, YMFlow.Lib.Laplace.th1, one_mul, add_zero]
  split_ifs <;> simp

theorem Kcoarse_row (W0 : LocalAction N c Cj) (X : Lie N) (n : Fin 3) (z : Pt ℤ) (i j : CellIdx 1 N) :
    Kcoarse W0 X n 0 z i j =
      YMFlow.Lib.Taylor.hessC W0.toLocalTerms (YMFlow.Lib.Taylor.thB 1) X (i.link 0) (j.link z) (lieBasis N i.2.2) (lieBasis N j.2.2) n := by
  have h := (YMFlow.Lib.Taylor.hess_TD W0.toLocalTerms (YMFlow.Lib.Taylor.thB 1) zero_le_one le_rfl abs_thB_one X (i.link 0) (j.link z)
    (lieBasis N i.2.2) (lieBasis N j.2.2)).taylor n
  rw [← h]
  unfold Kcoarse tKernelOf
  congr 1
  funext t
  beta_reduce
  rw [YMFlow.Lib.Taylor.magField_eq_CovOps]

theorem Kcoarse_row_bound (W0 : LocalAction N c Cj) : ∃ C : ℝ, 0 ≤ C ∧ ∀ X : Lie N, ‖X‖ = 1 → ∀ n z i j,
    |Kcoarse W0 X n 0 z i j| ≤ C * Real.exp (-(c / 2 * pdist z 0)) := by
  refine ⟨24 * (1 + YMFlow.Lib.Taylor.Cb N * 3) ^ 4 * YMFlow.Lib.Taylor.MW W0.toLocalTerms, ?_, fun X hX n z i j => ?_⟩
  · have := YMFlow.Lib.Taylor.MW_nonneg W0.toLocalTerms; positivity
  rw [Kcoarse_row]
  refine (YMFlow.Lib.Taylor.abs_hessC_le W0.toLocalTerms (YMFlow.Lib.Taylor.thB 1) zero_le_one le_rfl abs_thB_one X _ _ _ _ n).trans (le_of_eq ?_)
  have e1 : YMFlow.Lib.Taylor.kap X (lieBasis N i.2.2) (lieBasis N j.2.2) 1 0 (i.link 0) = 3 := by
    unfold YMFlow.Lib.Taylor.kap
    rw [YMFlow.Lib.SUChart.norm_lieBasis, YMFlow.Lib.SUChart.norm_lieBasis, hX, YMFlow.Lib.Taylor.link_one_CovOps]
    norm_num
  have e2 : (j.link z).1 = z := by
    funext α; simp [CellIdx.link, Fin.val_eq_zero]
  rw [e1, e2, YMFlow.Lib.Taylor.link_one_CovOps, YMFlow.Lib.LatticeSym.pdist_comm']

/-- **The coefficients of `𝒦` decay uniformly in `X`.** -/
theorem Kcoarse_unif (W0 : LocalAction N c Cj) : ∃ C : ℝ, 0 ≤ C ∧ ∀ X : Lie N, ‖X‖ = 1 → ∀ Kz,
    (Kcoarse W0 X).IsCovariantWith (M2.adCell X 1) (M2.adCell X 1) Kz →
      ∀ z n i j, |Kz z n i j| ≤ C * Real.exp (-(c / 4 * pdist z 0)) := by
  obtain ⟨C, hC0, hC⟩ := Kcoarse_row_bound W0
  obtain ⟨B, hB0, hB⟩ := normA_adIdx N
  set nA : ℝ := Fintype.card (CellIdx 1 N) * (Fintype.card (CellIdx 1 N) * B)
  have hnA : 0 ≤ nA := by positivity
  have hc : 0 < c / 2 := by have := W0.toLocalTerms.c_pos; positivity
  have hp := YMFlow.Lib.Series.powA_nonneg 4 hc
  refine ⟨3 * ((1 + nA + nA * nA) * C) * YMFlow.Lib.Series.powA 4 (c / 2), by positivity, fun X hX Kz hK z n i j => ?_⟩
  rw [YMFlow.Lib.Taylor.coeff_eq hK z]
  set A := M2.adCell X 1
  have hA : YMFlow.Lib.Taylor.normA A ≤ nA := hB X hX _ _ _ _
  have hA0 := YMFlow.Lib.Taylor.normA_nonneg A
  have hz := YMFlow.Lib.Series.pdist_nonneg' z 0
  have hw : |(-((z 0 : ℝ) * (z 1 : ℝ) / 2))| ≤ (pdist z 0 : ℝ) ^ 2 := by
    rw [abs_neg, abs_div, abs_mul, abs_two]
    have h0 := YMFlow.Lib.LatticeSym.abs_le_pdist z 0
    have h1 := YMFlow.Lib.LatticeSym.abs_le_pdist z 1
    nlinarith [abs_nonneg (z 0 : ℝ), abs_nonneg (z 1 : ℝ)]
  have hb := YMFlow.Lib.Taylor.abs_rexp_le (-((z 0 : ℝ) * (z 1 : ℝ) / 2)) A (fun n => Kcoarse W0 X n 0 z)
    (by positivity : 0 ≤ C * Real.exp (-(c / 2 * pdist z 0))) (fun m i j => hC X hX m z i j) n i j
  refine hb.trans ?_
  have hpe := YMFlow.Lib.Series.pow_exp_le 4 hc hz
  have hw2 : (-((z 0 : ℝ) * (z 1 : ℝ) / 2)) ^ 2 ≤ (pdist z 0 : ℝ) ^ 4 := by
    have := sq_abs (-((z 0 : ℝ) * (z 1 : ℝ) / 2))
    rw [← this]
    nlinarith [abs_nonneg (-((z 0 : ℝ) * (z 1 : ℝ) / 2))]
  have hpoly : 1 + |(-((z 0 : ℝ) * (z 1 : ℝ) / 2))| + (-((z 0 : ℝ) * (z 1 : ℝ) / 2)) ^ 2 ≤
      3 * (1 + (pdist z 0 : ℝ)) ^ 4 := by
    nlinarith [pow_le_pow_left₀ hz (show (pdist z 0 : ℝ) ≤ 1 + pdist z 0 by linarith) 2,
      pow_le_pow_left₀ hz (show (pdist z 0 : ℝ) ≤ 1 + pdist z 0 by linarith) 4,
      one_le_pow₀ (show (1 : ℝ) ≤ 1 + pdist z 0 by linarith) (n := 4),
      pow_le_pow_right₀ (show (1 : ℝ) ≤ 1 + pdist z 0 by linarith) (show 2 ≤ 4 by norm_num)]
  have hAA : 1 + YMFlow.Lib.Taylor.normA A + YMFlow.Lib.Taylor.normA A * YMFlow.Lib.Taylor.normA A ≤ 1 + nA + nA * nA := by gcongr
  calc (1 + |(-((z 0 : ℝ) * (z 1 : ℝ) / 2))| + (-((z 0 : ℝ) * (z 1 : ℝ) / 2)) ^ 2) *
        (1 + YMFlow.Lib.Taylor.normA A + YMFlow.Lib.Taylor.normA A * YMFlow.Lib.Taylor.normA A) * (C * Real.exp (-(c / 2 * pdist z 0)))
      ≤ (3 * (1 + (pdist z 0 : ℝ)) ^ 4) * (1 + nA + nA * nA) * (C * Real.exp (-(c / 2 * pdist z 0))) := by gcongr
    _ = 3 * ((1 + nA + nA * nA) * C) * ((1 + (pdist z 0 : ℝ)) ^ 4 * Real.exp (-(c / 2 * pdist z 0))) := by ring
    _ ≤ 3 * ((1 + nA + nA * nA) * C) * (YMFlow.Lib.Series.powA 4 (c / 2) * Real.exp (-(c / 2 / 2 * pdist z 0))) := by gcongr
    _ = _ := by rw [show c / 2 / 2 = c / 4 by ring]; ring

/-! ## The symbols -/

section Symbol
variable {ι κ : Type}

theorem norm_tSymbol_le {Oz : Pt ℤ → Fin 3 → Matrix ι κ ℝ} {a C : ℝ} (ha : 0 < a)
    (h : ∀ z n i j, |Oz z n i j| ≤ C * Real.exp (-(a * pdist z 0))) (n : Fin 3) (k : Dir → ℝ) (i : ι) (j : κ) :
    ‖tSymbol Oz n k i j‖ ≤ C * YMFlow.Lib.Series.sumS 0 a := by
  have hs := (YMFlow.Lib.Series.summable_pow_exp ha 0).mul_left C
  rw [YMFlow.Lib.Series.sumS, ← tsum_mul_left]
  refine tsum_of_norm_bounded hs.hasSum fun z => ?_
  rw [norm_mul, YMFlow.Lib.Misc.norm_wave, mul_one, Complex.norm_real, Real.norm_eq_abs, pow_zero, one_mul]
  exact h z n i j

theorem ewave_shift_Slope (k : Dir → ℝ) (z : Pt ℤ) (j : Dir) (s : ℝ) :
    ewave (k + s • Pi.single j 1) z = Complex.exp (((kdot k z + s * (z j : ℝ) : ℝ) : ℂ) * Complex.I) := by
  rw [ewave]
  congr 3
  simp only [kdot, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib, Pi.single_apply]
  congr 1
  simp

theorem norm_momDeriv_tSymbol_le {Oz : Pt ℤ → Fin 3 → Matrix ι κ ℝ} {a C : ℝ} (ha : 0 < a)
    (h : ∀ z n i j, |Oz z n i j| ≤ C * Real.exp (-(a * pdist z 0))) (n : Fin 3) (j : Dir) (k : Dir → ℝ)
    (i : ι) (i' : κ) : ‖momDeriv (tSymbol Oz n) j k i i'‖ ≤ C * YMFlow.Lib.Series.sumS 1 a := by
  have hs := (YMFlow.Lib.Series.summable_pow_exp ha 1).mul_left C
  let g : Pt ℤ → ℝ → ℂ := fun z s => ((Oz z n i i' : ℝ) : ℂ) * ewave (k + s • Pi.single j 1) z
  let g' : Pt ℤ → ℝ → ℂ := fun z s => ((Oz z n i i' : ℝ) : ℂ) *
    (ewave (k + s • Pi.single j 1) z * (((z j : ℝ) : ℂ) * Complex.I))
  have hd : ∀ z s, HasDerivAt (g z) (g' z s) s := by
    intro z s
    have h1 : HasDerivAt (fun s : ℝ => kdot k z + s * (z j : ℝ)) (z j : ℝ) s := by
      simpa using ((hasDerivAt_id s).mul_const (z j : ℝ)).const_add (kdot k z)
    have h2 := ((h1.ofReal_comp.mul_const Complex.I).cexp).const_mul ((Oz z n i i' : ℝ) : ℂ)
    simp only [g, g', YMFlow.Lib.Torus.ewave_shift_Slope]
    exact h2
  have hb : ∀ z s, ‖g' z s‖ ≤ C * ((1 + (pdist z 0 : ℝ)) ^ 1 * Real.exp (-(a * pdist z 0))) := by
    intro z s
    simp only [g']
    rw [norm_mul, norm_mul, YMFlow.Lib.Misc.norm_wave, norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, one_mul, mul_one, pow_one]
    have h1 := YMFlow.Lib.LatticeSym.abs_le_pdist z j
    have h2 := h z n i i'
    calc |Oz z n i i'| * |(z j : ℝ)| ≤ (C * Real.exp (-(a * pdist z 0))) * (1 + pdist z 0) :=
          mul_le_mul h2 (h1.trans (by linarith)) (abs_nonneg _) ((abs_nonneg _).trans h2)
      _ = _ := by ring
  have h0 : Summable fun z => g z 0 := by
    refine ((YMFlow.Lib.Series.summable_pow_exp ha 0).mul_left C).of_norm_bounded fun z => ?_
    simp only [g]
    rw [norm_mul, YMFlow.Lib.Misc.norm_wave, mul_one, Complex.norm_real, Real.norm_eq_abs, pow_zero, one_mul]
    exact h z n i i'
  have hD := hasDerivAt_tsum hs hd hb h0 0
  have e : momDeriv (tSymbol Oz n) j k i i' = ∑' z, g' z 0 := hD.deriv
  rw [e, YMFlow.Lib.Series.sumS, ← tsum_mul_left]
  exact tsum_of_norm_bounded hs.hasSum fun z => hb z 0

end Symbol

end YMFlow.Lib.Torus
end
end

section

noncomputable section

open scoped ContDiff Topology
open Filter

namespace YMFlow.Lib.Torus

open YMFlow

variable {ι κ : Type} {Λ : Type} {e : Λ → ℝ}

theorem kbox_norm {k : Dir → ℝ} (hk : k ∈ kbox) : ‖k‖ ≤ 4 :=
  (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i => by
    rw [Real.norm_eq_abs]; exact (kbox_abs hk i).trans Real.pi_le_four

theorem zero_mem_kbox : (0 : Dir → ℝ) ∈ kbox :=
  ⟨fun _ => by simpa using Real.pi_pos.le, fun _ => Real.pi_pos.le⟩

theorem ord0_of_entries [Fintype ι] [Fintype κ] {p : ℤ} {F : Λ → MF ι κ}
    (h : ∀ a b, ∃ C : ℝ, ∀ l, ∀ k ∈ kbox, ‖F l k a b‖ ≤ C * jw (e l) k ^ p) : Ord0 e p F := by
  choose C hC using h
  refine ⟨∑ a, ∑ b, C a b, fun l k hk => ?_⟩
  simp only [YMFlow.Lib.Misc.mb, Finset.sum_mul]
  exact Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hC a b l k hk

/-- A smooth function of `k` alone has order `0`. -/
theorem os_fixed [Fintype ι] [Fintype κ] (he : EOk e) {f : MF ι κ} (hf : Sm f) (n : ℕ) :
    OS e n 0 fun _ => f := by
  have h0 : ∀ {f : MF ι κ}, Sm f → ∀ p : ℤ, p ≤ 0 → OS e 0 p fun _ => f := by
    intro f hf p hp
    have : OS e 0 0 fun _ : Λ => f := by
      refine ⟨fun _ => hf, ord0_of_entries fun a b => ?_⟩
      obtain ⟨C, hC⟩ := YMFlow.Lib.Misc.isCompact_kbox.exists_bound_of_continuousOn (hf a b).continuous.continuousOn
      exact ⟨C, fun l k hk => by rw [zpow_zero, mul_one]; exact hC k hk⟩
    exact this.mono he hp
  have : ∀ (n : ℕ) {f : MF ι κ}, Sm f → ∀ p : ℤ, p ≤ 0 → OS e n p fun _ => f := by
    intro n
    induction n with
    | zero => exact h0
    | succ n ih => exact fun hf p hp => OS.mk' (h0 hf p hp) fun j => ih (hf.deriv j) _ (by omega)
  exact this n hf 0 le_rfl

/-! ## Differences along a line -/

theorem forward_bound {φ φ1 φ2 : ℝ → ℂ} {s M : ℝ} (hs : 0 ≤ s) (h0 : ∀ t, HasDerivAt φ (φ1 t) t)
    (h1 : ∀ t, HasDerivAt φ1 (φ2 t) t) (hM : ∀ t ∈ Set.Icc 0 s, ‖φ2 t‖ ≤ M) :
    ‖φ s - φ 0 - s * φ1 0‖ ≤ M * s * s := by
  have b1 : ∀ t ∈ Set.Icc 0 s, ‖φ1 t - φ1 0‖ ≤ M * s := by
    intro t ht
    have h := norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := s) (C := M)
      (fun x _ => (h1 x).hasDerivWithinAt) (fun x hx => hM x ⟨hx.1, hx.2.le⟩) t ht
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM t ht)
    exact h.trans (mul_le_mul_of_nonneg_left (by linarith [ht.2]) hM0)
  have h2 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => φ t - t * φ1 0) (φ1 t - φ1 0) t := fun t => by
    exact ((h0 t).fun_sub ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (φ1 0))).congr_deriv (by simp)
  have h := norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := s) (C := M * s)
    (fun x _ => (h2 x).hasDerivWithinAt) (fun x hx => b1 x ⟨hx.1, hx.2.le⟩) s ⟨hs, le_rfl⟩
  rw [sub_zero] at h
  refine le_trans (le_of_eq ?_) h
  congr 1
  push_cast
  ring

theorem central_bound {φ φ1 φ2 φ3 : ℝ → ℂ} {s M : ℝ} (hs : 0 ≤ s) (h0 : ∀ t, HasDerivAt φ (φ1 t) t)
    (h1 : ∀ t, HasDerivAt φ1 (φ2 t) t) (h2 : ∀ t, HasDerivAt φ2 (φ3 t) t) (hM : ∀ t, |t| ≤ s → ‖φ3 t‖ ≤ M) :
    ‖φ s - φ (-s) - 2 * s * φ1 0‖ ≤ 2 * M * s * s * s := by
  -- `ψ(t) = φ(t) - φ(-t)` has `ψ'(t) = φ₁(t) + φ₁(-t)`, `ψ'' = φ₂(t) - φ₂(-t)`
  have hn : ∀ {f f' : ℝ → ℂ}, (∀ t, HasDerivAt f (f' t) t) → ∀ t, HasDerivAt (fun t => f (-t)) (-f' (-t)) t :=
    fun h t => ((h (-t)).scomp t (hasDerivAt_neg t)).congr_deriv (by simp)
  have k1 : ∀ t, HasDerivAt (fun t => φ t - φ (-t)) (φ1 t + φ1 (-t)) t := fun t =>
    ((h0 t).fun_sub (hn h0 t)).congr_deriv (by simp)
  have k2 : ∀ t, HasDerivAt (fun t => φ1 t + φ1 (-t)) (φ2 t - φ2 (-t)) t := fun t =>
    ((h1 t).fun_add (hn h1 t)).congr_deriv (by simp [sub_eq_add_neg])
  have k3 : ∀ t, HasDerivAt (fun t => φ2 t - φ2 (-t)) (φ3 t + φ3 (-t)) t := fun t =>
    ((h2 t).fun_sub (hn h2 t)).congr_deriv (by simp)
  have b : ∀ t ∈ Set.Icc 0 s, ‖φ2 t - φ2 (-t)‖ ≤ 2 * M * s := by
    intro t ht
    have h := norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := s) (C := 2 * M)
      (fun x _ => (k3 x).hasDerivWithinAt) (fun x hx => by
        have e1 := hM x (by rw [abs_of_nonneg hx.1]; exact hx.2.le)
        have e2 := hM (-x) (by rw [abs_neg, abs_of_nonneg hx.1]; exact hx.2.le)
        exact (norm_add_le _ _).trans (by linarith)) t ht
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM t (by rw [abs_of_nonneg ht.1]; exact ht.2))
    simp only [neg_zero, sub_self, sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_left ht.2 (by linarith))
  have h := forward_bound hs k1 k2 b
  refine le_trans (le_of_eq ?_) h
  congr 1
  simp only [neg_zero, sub_self, sub_zero]
  ring

/-! ## Steps `|k|` -/

/-- The directional derivative. -/
def dd (f : (Dir → ℝ) → ℂ) (j : Dir) (k : Dir → ℝ) : ℂ := fderiv ℝ f k (Pi.single j 1)

theorem contDiff_dd {f : (Dir → ℝ) → ℂ} (hf : ContDiff ℝ ∞ f) (j : Dir) : ContDiff ℝ ∞ (dd f j) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem hasDerivAt_dd {f : (Dir → ℝ) → ℂ} (hf : ContDiff ℝ ∞ f) (j : Dir) (k : Dir → ℝ) (t : ℝ) :
    HasDerivAt (fun t : ℝ => f (k + t • Pi.single j 1)) (dd f j (k + t • Pi.single j 1)) t := by
  have h1 : HasDerivAt (fun s : ℝ => k + s • (Pi.single j 1 : Dir → ℝ)) (Pi.single j 1) t := by
    simpa using ((hasDerivAt_id t).smul_const (Pi.single j 1 : Dir → ℝ)).const_add k
  exact ((hf.differentiable (by simp) (k + t • Pi.single j 1)).hasFDerivAt).comp_hasDerivAt t h1

theorem bounded_ball {f : (Dir → ℝ) → ℂ} (hf : ContDiff ℝ ∞ f) (ρ : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ k, ‖k‖ ≤ ρ → ‖f k‖ ≤ M := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Dir → ℝ) ρ).exists_bound_of_continuousOn hf.continuous.continuousOn
  exact ⟨max C 0, le_max_right _ _, fun k hk => (hC k (by simpa using hk)).trans (le_max_left _ _)⟩

theorem norm_shift_le (k : Dir → ℝ) (t : ℝ) (j : Dir) : ‖k + t • (Pi.single j 1 : Dir → ℝ)‖ ≤ ‖k‖ + |t| := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Pi.norm_single, norm_one, mul_one, Real.norm_eq_abs]

theorem le_of_forall_gt {x C r : ℝ} (n : ℕ) (h : ∀ s, r < s → s < r + 1 → x ≤ C * s ^ n) : x ≤ C * r ^ n := by
  have hc : Tendsto (fun s : ℝ => C * s ^ n) (𝓝[>] r) (𝓝 (C * r ^ n)) :=
    ((continuous_const.mul (continuous_pow n)).tendsto r).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto hc ?_
  filter_upwards [Ioo_mem_nhdsGT (show r < r + 1 by linarith)] with s hs using h s hs.1 hs.2

theorem step_f {g : (Dir → ℝ) → ℂ} (hg : ContDiff ℝ ∞ g) (ρ : ℝ)
    (h : ∃ C : ℝ, ∀ k, ‖k‖ ≤ 2 * ρ + 1 → ‖g k‖ ≤ C * ‖k‖ ^ 2) (i : Dir) :
    ∃ C : ℝ, ∀ k, ‖k‖ ≤ ρ → ‖dd g i k‖ ≤ C * ‖k‖ := by
  obtain ⟨C, hC⟩ := h
  obtain ⟨M, hM0, hM⟩ := bounded_ball (contDiff_dd (contDiff_dd hg i) i) (2 * ρ + 1)
  refine ⟨5 * |C| + M, fun k hk => ?_⟩
  suffices H : ‖dd g i k‖ ≤ (5 * |C| + M) * ‖k‖ ^ 1 by simpa using H
  refine le_of_forall_gt 1 fun s h1 h2 => ?_
  have hk0 := norm_nonneg k
  have hs : 0 < s := lt_of_le_of_lt hk0 h1
  have hb := forward_bound hs.le (hasDerivAt_dd hg i k) (hasDerivAt_dd (contDiff_dd hg i) i k) fun t ht =>
    hM _ ((norm_shift_le k t i).trans (by rw [abs_of_nonneg ht.1]; linarith [ht.2]))
  simp only [zero_smul, add_zero] at hb
  have hC' : ∀ x, ‖x‖ ≤ 2 * ρ + 1 → ‖g x‖ ≤ |C| * ‖x‖ ^ 2 := fun x hx =>
    (hC x hx).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
  have n1 := norm_shift_le k s i
  rw [abs_of_pos hs] at n1
  have g1 : ‖g (k + s • Pi.single i 1)‖ ≤ |C| * (2 * s) ^ 2 :=
    (hC' _ (n1.trans (by linarith))).trans (by gcongr; linarith)
  have g2 : ‖g k‖ ≤ |C| * s ^ 2 := (hC' _ (by linarith)).trans (by gcongr)
  have key : s * ‖dd g i k‖ ≤ s * ((5 * |C| + M) * s ^ 1) := by
    have e : (s : ℂ) * dd g i k = (g (k + s • Pi.single i 1) - g k) -
        (g (k + s • Pi.single i 1) - g k - s * dd g i k) := by ring
    have e' : s * ‖dd g i k‖ = ‖(s : ℂ) * dd g i k‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le]
    rw [e', e]
    refine (norm_sub_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans (add_le_add g1 g2)) hb).trans (le_of_eq ?_))
    ring
  exact le_of_mul_le_mul_left key hs

theorem step_c {g : (Dir → ℝ) → ℂ} (hg : ContDiff ℝ ∞ g) (ρ : ℝ)
    (h : ∃ C : ℝ, ∀ k, ‖k‖ ≤ 2 * ρ + 1 → ‖g k‖ ≤ C * ‖k‖ ^ 3) (i : Dir) :
    ∃ C : ℝ, ∀ k, ‖k‖ ≤ ρ → ‖dd g i k‖ ≤ C * ‖k‖ ^ 2 := by
  obtain ⟨C, hC⟩ := h
  have hg1 := contDiff_dd hg i
  have hg2 := contDiff_dd hg1 i
  obtain ⟨M, hM0, hM⟩ := bounded_ball (contDiff_dd hg2 i) (2 * ρ + 1)
  refine ⟨8 * |C| + M, fun k hk => le_of_forall_gt 2 fun s h1 h2 => ?_⟩
  have hk0 := norm_nonneg k
  have hs : 0 < s := lt_of_le_of_lt hk0 h1
  have hb := central_bound hs.le (hasDerivAt_dd hg i k) (hasDerivAt_dd hg1 i k) (hasDerivAt_dd hg2 i k) fun t ht =>
    hM _ ((norm_shift_le k t i).trans (by linarith))
  simp only [zero_smul, add_zero] at hb
  have hC' : ∀ x, ‖x‖ ≤ 2 * ρ + 1 → ‖g x‖ ≤ |C| * ‖x‖ ^ 3 := fun x hx =>
    (hC x hx).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
  have g0 : ∀ t : ℝ, |t| = s → ‖g (k + t • Pi.single i 1)‖ ≤ |C| * (2 * s) ^ 3 := fun t ht => by
    have n1 := norm_shift_le k t i
    rw [ht] at n1
    exact (hC' _ (n1.trans (by linarith))).trans (by gcongr; linarith)
  have g1 := g0 s (abs_of_pos hs)
  have g2 := g0 (-s) (by rw [abs_neg, abs_of_pos hs])
  have key : 2 * s * ‖dd g i k‖ ≤ 2 * s * ((8 * |C| + M) * s ^ 2) := by
    have e : 2 * (s : ℂ) * dd g i k = (g (k + s • Pi.single i 1) - g (k + (-s) • Pi.single i 1)) -
        (g (k + s • Pi.single i 1) - g (k + (-s) • Pi.single i 1) - 2 * s * dd g i k) := by ring
    have e' : 2 * s * ‖dd g i k‖ = ‖2 * (s : ℂ) * dd g i k‖ := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le, Complex.norm_two]
    rw [e', e]
    refine (norm_sub_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans (add_le_add g1 g2)) hb).trans (le_of_eq ?_))
    ring
  exact le_of_mul_le_mul_left key (by positivity)

/-! ## The matrix versions -/

theorem momDeriv_eq_dd {f : MF ι κ} (hf : Sm f) (j : Dir) (k : Dir → ℝ) (a : ι) (b : κ) :
    momDeriv f j k a b = dd (fun k => f k a b) j k := momDeriv_eq_fderiv hf j k a b

theorem momDeriv2_eq_dd {f : MF ι κ} (hf : Sm f) (j i : Dir) (k : Dir → ℝ) (a : ι) (b : κ) :
    momDeriv (momDeriv f j) i k a b = dd (dd (fun k => f k a b) j) i k := by
  rw [momDeriv_eq_dd (hf.deriv j)]
  congr 1
  funext k
  exact momDeriv_eq_dd hf j k a b

/-- A smooth `f = O(|k|³)` has order three with two derivatives; its second derivatives vanish at `0`. -/
theorem os3 [Fintype ι] [Fintype κ] {f : MF ι κ} (hf : Sm f)
    (h : ∀ a b, ∃ C : ℝ, ∀ k, ‖k‖ ≤ 19 → ‖f k a b‖ ≤ C * ‖k‖ ^ 3) :
    (OS e 2 3 fun _ => f) ∧ (∀ j, momDeriv f j 0 = 0) ∧ ∀ j i, momDeriv (momDeriv f j) i 0 = 0 := by
  have s1 : ∀ a b j, ∃ C : ℝ, ∀ k, ‖k‖ ≤ 9 → ‖dd (fun k => f k a b) j k‖ ≤ C * ‖k‖ ^ 2 := fun a b j =>
    step_c (hf a b) 9 (by norm_num; exact h a b) j
  have s2 : ∀ a b j i, ∃ C : ℝ, ∀ k, ‖k‖ ≤ 4 → ‖dd (dd (fun k => f k a b) j) i k‖ ≤ C * ‖k‖ := fun a b j i =>
    step_f (contDiff_dd (hf a b) j) 4 (by norm_num; exact s1 a b j) i
  have conv : ∀ (C : ℝ) (l : Λ) (k : Dir → ℝ) (n : ℕ), C * ‖k‖ ^ n ≤ |C| * jw (e l) k ^ (n : ℤ) := fun C l k n => by
    rw [zpow_natCast]
    have := (YMFlow.Lib.Resolvent.norm_le_kEuc k).trans (kEuc_le_jw (e l) k)
    calc C * ‖k‖ ^ n ≤ |C| * ‖k‖ ^ n := mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
      _ ≤ _ := by gcongr
  refine ⟨?_, fun j => ?_, fun j i => ?_⟩
  · refine OS.mk' ⟨fun _ => hf, ord0_of_entries fun a b => ?_⟩ fun j =>
      OS.mk' ⟨fun _ => hf.deriv j, ord0_of_entries fun a b => ?_⟩ fun i =>
        ⟨fun _ => (hf.deriv j).deriv i, ord0_of_entries fun a b => ?_⟩
    · obtain ⟨C, hC⟩ := h a b
      exact ⟨|C|, fun l k hk => (hC k ((kbox_norm hk).trans (by norm_num))).trans (conv C l k 3)⟩
    · obtain ⟨C, hC⟩ := s1 a b j
      refine ⟨|C|, fun l k hk => ?_⟩
      rw [momDeriv_eq_dd hf]
      exact (hC k ((kbox_norm hk).trans (by norm_num))).trans (conv C l k 2)
    · obtain ⟨C, hC⟩ := s2 a b j i
      refine ⟨|C|, fun l k hk => ?_⟩
      rw [momDeriv2_eq_dd hf]
      have := conv C l k 1
      rw [pow_one] at this
      exact (hC k (kbox_norm hk)).trans this
  · ext a b
    obtain ⟨C, hC⟩ := s1 a b j
    have := hC 0 (by simp)
    rw [momDeriv_eq_dd hf]
    simpa using this
  · ext a b
    obtain ⟨C, hC⟩ := s2 a b j i
    have := hC 0 (by simp)
    rw [momDeriv2_eq_dd hf]
    simpa using this

/-- The mean value inequality from the origin. -/
theorem sub_zero_le {f : (Dir → ℝ) → ℂ} (hf : ContDiff ℝ ∞ f) {C : ℝ} (hC : ∀ j, ∀ k ∈ kbox, ‖dd f j k‖ ≤ C)
    {k : Dir → ℝ} (hk : k ∈ kbox) : ‖f k - f 0‖ ≤ 4 * C * ‖k‖ := by
  have hb : ∀ x ∈ kbox, ‖fderiv ℝ f x‖ ≤ 4 * C := by
    intro x hx
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 x hx)
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    have hv : v = ∑ j, v j • (Pi.single j 1 : Dir → ℝ) := by
      funext i; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hv, map_sum]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ j, ‖fderiv ℝ f x (v j • Pi.single j 1)‖ ≤ ∑ _j : Dir, ‖v‖ * C := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [map_smul, norm_smul]
          exact mul_le_mul (norm_le_pi_norm v j) (hC j x hx) (norm_nonneg _) (norm_nonneg _)
      _ = 4 * C * ‖v‖ := by simp; ring
  have hconv : Convex ℝ kbox := convex_Icc _ _
  simpa using hconv.norm_image_sub_le_of_norm_fderiv_le (fun x _ => hf.differentiable (by simp) x) hb zero_mem_kbox hk

/-- Bounded values and first derivatives: order `0`, and order `1` after subtraction of the value at `0`. -/
theorem os_bdd1 [Fintype ι] [Fintype κ] (he : EOk e) {F : Λ → MF ι κ} (hs : ∀ l, Sm (F l)) (h0 : Ord0 e 0 F)
    (h1 : ∀ j, Ord0 e 0 fun l => momDeriv (F l) j) :
    OS e 1 0 F ∧ OS e 1 1 fun l k => F l k - F l 0 := by
  refine ⟨OS.mk' ⟨hs, h0⟩ fun j => ⟨fun l => (hs l).deriv j, (h1 j).mono he (by norm_num)⟩, ?_⟩
  have hsub : ∀ l, Sm fun k => F l k - F l 0 := fun l a b => (hs l a b).sub contDiff_const
  refine OS.mk' ⟨hsub, ord0_of_entries fun a b => ?_⟩ fun j => ⟨fun l => (hsub l).deriv j, ?_⟩
  · choose C hC using h1
    have hCn : ∀ j, ∀ l, ∀ k ∈ kbox, ‖dd (fun k => F l k a b) j k‖ ≤ ∑ j, |C j| := by
      intro j l k hk
      have := (YMFlow.Lib.Misc.entry_le_mb _ a b).trans (hC j l k hk)
      beta_reduce at this
      rw [zpow_zero, mul_one, momDeriv_eq_dd (hs l)] at this
      exact this.trans ((le_abs_self _).trans
        (Finset.single_le_sum (f := fun j => |C j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)))
    refine ⟨4 * ∑ j, |C j|, fun l k hk => ?_⟩
    have h := sub_zero_le (hs l a b) (fun j => hCn j l) hk
    rw [zpow_one]
    exact h.trans (mul_le_mul_of_nonneg_left ((YMFlow.Lib.Resolvent.norm_le_kEuc k).trans (kEuc_le_jw _ _)) (by positivity))
  · obtain ⟨C, hC⟩ := h1 j
    refine ⟨C, fun l k hk => ?_⟩
    have e1 : momDeriv (fun k => F l k - F l 0) j = momDeriv (F l) j := by
      funext k; ext a b
      exact (((hs l).hd j k a b).sub_const _).deriv
    beta_reduce
    rw [e1, sub_self]
    exact hC l k hk

end YMFlow.Lib.Torus
end
end
