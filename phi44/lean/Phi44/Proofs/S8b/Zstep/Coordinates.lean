module

public import Phi44.Statements.S8a.Coordinates
public import Phi44.Statements.Foundations.S8b.FlowDomain
import Phi44.Proofs.Foundations.S7.RefMat.ReferenceSmooth
import Phi44.Proofs.S8b.Zstep.Implicit
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # Smooth coordinates for the bare-mass family (paper lines 2213–2217) -/

open Filter
open scoped Topology ContDiff

namespace Phi44.Proofs

private theorem zstep_precision_smooth (b N : ℕ) [NeZero b] [NeZero N] (m : ℕ)
    {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t) (x y : TorusSite N) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => (refCov b m N p.1 p.2)⁻¹ x y) (ν, t) := by
  apply ((referenceMatricesContDiff b N m).1 x y).2.contDiffAt
  exact (isOpen_Ioi.prod isOpen_Ioi).mem_nhds ⟨hν, ht⟩

private theorem zstep_massKernel_smooth (b N : ℕ) [NeZero b] [NeZero N] (m : ℕ)
    {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t) (x y : TorusSite N) :
    ContDiffAt ℝ 1 (fun v => refInvDerivT b m N v t x y) ν := by
  let P (p : ℝ × ℝ) := (refCov b m N p.1 p.2)⁻¹ x y
  have hp : ContDiffAt ℝ ∞ (fun v : ℝ => (v, t)) ν := by fun_prop
  have hL : ContDiffAt ℝ 1 (fun v : ℝ => fderiv ℝ P (v, t)) ν :=
    ((zstep_precision_smooth b N m hν ht x y).fderiv_right (by simp)).comp ν (hp.of_le (by simp))
  have hval : ContDiffAt ℝ 1 (fun v : ℝ => fderiv ℝ P (v, t) (0, 1)) ν :=
    hL.clm_apply contDiffAt_const
  apply hval.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioi.mem_nhds hν] with v hv
  have hf := (zstep_precision_smooth b N m hv ht x y).differentiableAt (by simp)
  have hpar : HasDerivAt (fun u : ℝ => (v, u)) (0, 1) t :=
    (hasDerivAt_const t v).prodMk (hasDerivAt_id t)
  exact (hf.hasFDerivAt.comp_hasDerivAt t hpar).deriv

section Flow

variable {b Q M : ℕ} [NeZero b] [NeZero Q]
variable {m : ℕ} {g t : ℝ}

private theorem zstep_avg_smooth (h : FlowGaussianAverages.Stmt) (hb : 3 ≤ b) (ho : Odd b)
    (he : Even Q) (hg : 0 < g) (hm : m ≤ M) {l v : ℝ}
    (hv : v ∈ Set.Icc (1 / 2 : ℝ) 2) (ht : t ∈ Set.Ioc (0 : ℝ) 1)
    {k : ℕ} (hk : k ∈ ({2, 4, 6} : Finset ℕ)) (xs : Fin k → TorusSite (levelSide Q b M m)) :
    ContDiffAt ℝ 1
      (fun p : ℝ × ℝ => refAvgDeriv b m (levelSide Q b M m) p.2 t k
        (flowEnergy b Q M p.1 g m) xs) (l, v) := by
  have hf := (h b Q M hb ho he l g hg m hm v hv t ht k hk xs).2.2.2.2.1
  exact hf.comp (l, v) (show ContDiffAt ℝ 1 (fun p : ℝ × ℝ => (p.1, p.2, t)) (l, v) by fun_prop)

/-- A family of fitted coordinates at a fixed scheduled mass is (C^1) if its
stiffnesses are interior roots and the fitted equation has positive slope. -/
public theorem zstep_flowCoords_contDiffOn
    (h : FlowGaussianAverages.Stmt) (hb : 3 ≤ b) (ho : Odd b) (he : Even Q)
    (hg : 0 < g) (hm : m ≤ M) (ht : t ∈ Set.Ioc (0 : ℝ) 1)
    {θ : ℝ} {S : Set ℝ} (hS : IsOpen S) {ν r gm : ℝ → ℝ}
    (hcoords : ∀ l ∈ S, IsCoords b m (levelSide Q b M m) θ t
      (flowEnergy b Q M l g m) (ν l) (r l) (gm l))
    (hinterior : ∀ l ∈ S, ν l ∈ Set.Ioo (1 / 2 : ℝ) 2)
    (hslope : ∀ l ∈ S, ∀ v ∈ Set.Icc (1 / 2 : ℝ) 2, ∃ d : ℝ, 0 < d ∧
      HasDerivWithinAt (coordPsi b m (levelSide Q b M m) t (flowEnergy b Q M l g m))
        d (Set.Icc (1 / 2 : ℝ) 2) v)
    {T P : ℝ} (hT : T ≠ 0) (hP : P ≠ 0)
    (htotal : ∀ v ∈ Set.Icc (1 / 2 : ℝ) 2,
      matrixTotal (refInvDerivT b m (levelSide Q b M m) v t) = T ∧
      tensorTotal (quarticProfile b m (levelSide Q b M m) v t) = P) :
    ContDiffOn ℝ 1 ν S ∧ ContDiffOn ℝ 1 r S ∧ ContDiffOn ℝ 1 gm S := by
  let N := levelSide Q b M m
  let H (l : ℝ) := flowEnergy b Q M l g m
  let B (p : ℝ × ℝ) := coordB b m N t (H p.1) p.2
  let F (p : ℝ × ℝ) := coordPsi b m N t (H p.1) p.2
  have hB (l : ℝ) (v : ℝ) (hv : v ∈ Set.Icc (1 / 2 : ℝ) 2) (x y : TorusSite N) :
      ContDiffAt ℝ 1 (fun p => B p x y) (l, v) := by
    have ha := zstep_avg_smooth h hb ho he hg hm (l := l) hv ht (k := 2) (by simp) ![x, y]
    have hv0 : 0 < v := lt_of_lt_of_le (by norm_num) hv.1
    have hp : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => (p.2, t)) (l, v) := by fun_prop
    have hprec : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => (refCov b m N p.1 p.2)⁻¹ x y) (v, t) :=
      (zstep_precision_smooth b N m hv0 ht.1 x y).of_le (by simp)
    have hp' := hprec.comp (l, v) hp
    exact ha.sub hp'
  have htotalB (l : ℝ) (v : ℝ) (hv : v ∈ Set.Icc (1 / 2 : ℝ) 2) :
      ContDiffAt ℝ 1 (fun p => matrixTotal (B p)) (l, v) :=
    ContDiffAt.sum fun y _ => hB l v hv 0 y
  have hF (l : ℝ) (v : ℝ) (hv : v ∈ Set.Icc (1 / 2 : ℝ) 2) :
      ContDiffAt ℝ 1 F (l, v) := by
    have hv0 : 0 < v := lt_of_lt_of_le (by norm_num) hv.1
    have hsB : ContDiffAt ℝ 1 (fun p => secondMoment (B p)) (l, v) :=
      ContDiffAt.sum fun y _ => contDiffAt_const.mul (hB l v hv 0 y)
    have hker (y : TorusSite N) :
        ContDiffAt ℝ 1 (fun p : ℝ × ℝ => refInvDerivT b m N p.2 t 0 y) (l, v) :=
      (zstep_massKernel_smooth b N m hv0 ht.1 0 y).comp (l, v) contDiffAt_snd
    have hsT : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => secondMoment (refInvDerivT b m N p.2 t)) (l, v) :=
      ContDiffAt.sum fun y _ => contDiffAt_const.mul (hker y)
    have hden : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => matrixTotal (refInvDerivT b m N p.2 t)) (l, v) :=
      ContDiffAt.sum fun y _ => hker y
    exact hsB.sub (((htotalB l v hv).mul hsT).div hden (by rw [(htotal v hv).1]; exact hT))
  have hν : ContDiffOn ℝ 1 ν S := by
    apply zstep_contDiffOn_fittedRoot (F := F) hS hinterior (fun l hl => (hcoords l hl).2.2.2.2.1)
    · intro l hl
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      · intro v hv
        obtain ⟨_, _, hd⟩ := hslope l hl v hv
        exact hd.continuousWithinAt
      · intro v hv
        rw [interior_Icc] at hv
        obtain ⟨d, hd, hder⟩ := hslope l hl v (Set.Ioo_subset_Icc_self hv)
        rwa [(hder.hasDerivAt (Icc_mem_nhds hv.1 hv.2)).deriv]
    · exact fun l hl => hF l (ν l) (Set.Ioo_subset_Icc_self (hinterior l hl))
    · intro l hl
      have hv := hinterior l hl
      obtain ⟨d, hd, hder⟩ := hslope l hl (ν l) (Set.Ioo_subset_Icc_self hv)
      exact ⟨d, hd.ne', hder.hasDerivAt (Icc_mem_nhds hv.1 hv.2)⟩
  refine ⟨hν, ?_, ?_⟩
  · intro l hl
    have hv := Set.Ioo_subset_Icc_self (hinterior l hl)
    have hfam : ContDiffAt ℝ 1 (fun u => (u, ν u)) l :=
      contDiffAt_id.prodMk ((hν l hl).contDiffAt (hS.mem_nhds hl))
    have hden : ContDiffAt ℝ 1 (fun u => ν u * T) l :=
      ((hν l hl).contDiffAt (hS.mem_nhds hl)).mul contDiffAt_const
    have hd : ν l * T ≠ 0 := mul_ne_zero (ne_of_gt (by linarith [hv.1])) hT
    have hr := ((htotalB l (ν l) hv).comp l hfam).div hden hd
    apply (hr.contDiffWithinAt (s := S)).congr_of_mem
    · intro u hu
      have htν := Set.Ioo_subset_Icc_self (hinterior u hu)
      have hdν : ν u * T ≠ 0 := mul_ne_zero (ne_of_gt (by linarith [htν.1])) hT
      have heq := (hcoords u hu).2.2.2.2.2.1
      rw [(htotal (ν u) htν).1] at heq
      exact ((div_eq_iff hdν).2 (by dsimp [B, H]; linarith only [heq])).symm
    · exact hl
  · intro l hl
    have hv := Set.Ioo_subset_Icc_self (hinterior l hl)
    have hfam : ContDiffAt ℝ 1 (fun u => (u, ν u)) l :=
      contDiffAt_id.prodMk ((hν l hl).contDiffAt (hS.mem_nhds hl))
    have ha : ContDiffAt ℝ 1 (fun p : ℝ × ℝ =>
        tensorTotal (refAvgDeriv b m N p.2 t 4 (H p.1))) (l, ν l) :=
      ContDiffAt.sum fun xs _ => zstep_avg_smooth h hb ho he hg hm hv ht (by simp) (Fin.cons 0 xs)
    have hden : ContDiffAt ℝ 1 (fun u => 6 * (ν u) ^ 2 * P) l :=
      (contDiffAt_const.mul (((hν l hl).contDiffAt (hS.mem_nhds hl)).pow 2)).mul contDiffAt_const
    have hd : 6 * (ν l) ^ 2 * P ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ (ne_of_gt (by linarith [hv.1])))) hP
    have hg' := (ha.comp l hfam).div hden hd
    apply (hg'.contDiffWithinAt (s := S)).congr_of_mem
    · intro u hu
      have htν := Set.Ioo_subset_Icc_self (hinterior u hu)
      have hdν : 6 * (ν u) ^ 2 * P ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ (ne_of_gt (by linarith [htν.1])))) hP
      have heq := (hcoords u hu).2.2.2.2.2.2
      rw [(htotal (ν u) htν).2] at heq
      exact ((div_eq_iff hdν).2 (by dsimp [H]; linarith only [heq])).symm
    · exact hl

end Flow

end Phi44.Proofs
