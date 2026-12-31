module

public import Phi44.Proofs.S8b.Tangent.Smooth
public import Phi44.Proofs.S8b.Tangent.Implicit
public import Phi44.Statements.S8a.Reference
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Local coordinate charts as the scheduled mass and bare mass vary.
The coordinate constraints hold on the physical part of each chart. -/

namespace Phi44.Proofs

open Filter Set
open scoped Topology ContDiff

variable {b Q M m : ℕ} [NeZero b] [NeZero Q]

/-- The factor in the zero-mode parts of the precision and its derivative
from Lemma 8.3 and paper line 2375. -/
@[expose] public noncomputable def tangentD (b m : ℕ) (t : ℝ) : ℝ :=
  (1 + t * tau b m)⁻¹

/-- Fit the stiffness by the implicit equation. The other coordinates
are then obtained from their total equations. -/
public theorem tangent_coordinate_chart (hAvg : FlowGaussianAverages.Stmt)
    (hRef : ReferenceTotals.partRef.Stmt) (hb : 3 ≤ b) (ho : Odd b) (he : Even Q)
    {l g ν r G θ t d : ℝ} (hg : 0 < g) (hm : m ≤ M) (hθ : θ ≤ 1)
    (hν : ν ∈ Ioo (1 / 2 : ℝ) 2)
    (hco : IsCoords b m (levelSide Q b M m) θ t (flowEnergy b Q M l g m) ν r G)
    (hbase : ∀ᶠ l' in 𝓝 l, ContDiff ℝ 8 (flowEnergy b Q M l' g m) ∧
      (∀ φ, flowEnergy b Q M l' g m (-φ) = flowEnergy b Q M l' g m φ) ∧
      IsLatticeSymmetric (flowEnergy b Q M l' g m))
    (hd : d ≠ 0)
    (hvert : HasDerivAt (coordPsi b m (levelSide Q b M m) t (flowEnergy b Q M l g m)) d ν) :
    let N := levelSide Q b M m
    let H (s : ℝ) := flowEnergy b Q M s g m
    ∃ V R G' : ℝ × ℝ → ℝ,
      V (l,t) = ν ∧ R (l,t) = r ∧ G' (l,t) = G ∧
      ContDiffAt ℝ 1 V (l,t) ∧ ContDiffAt ℝ 1 R (l,t) ∧ ContDiffAt ℝ 1 G' (l,t) ∧
      (∀ᶠ p in 𝓝 (l,t), p.2 ∈ Ioc 0 θ → 1 ≤ p.2 * (N : ℝ) ^ 2 →
        IsCoords b m N θ p.2 (H p.1) (V p) (R p) (G' p)) ∧
      (∀ᶠ p in 𝓝 (l,t), V p * R p * tangentD b m p.2 ^ 2 =
        matrixTotal (refAvgHessian b m N (V p) p.2 (H p.1)) - p.2 * tangentD b m p.2) ∧
      ∀ P : ℝ, HasDerivAt (fun s => coordPsi b m N s (H l) ν) P t →
        HasDerivAt (fun s => V (l,s)) (-P / d) t := by
  intro N H
  have hN : Even N := he.mul_right _
  obtain ⟨_, _, _, _, hRef⟩ := hRef
  have ht := hco.1.1
  have ht₁ : t ∈ Ioc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans hθ⟩
  have hden (u : ℝ) (hu : 0 < u) : 0 < 1 + u * tau b m := by
    have hτ : 0 ≤ tau b m := Finset.sum_nonneg fun _ _ => by positivity
    linarith only [mul_nonneg hu.le hτ]
  have hv : ν ∈ Icc (1 / 2 : ℝ) 2 := Ioo_subset_Icc_self hν
  have hv₀ := (by norm_num : (0 : ℝ) < 1 / 2).trans hν.1
  have hT := (hRef b hb ho N hN m ν hv t ht₁ hco.1.2.1).2.2.2.2.1
  have hT₀ : matrixTotal (refInvDerivT b m N ν t) ≠ 0 := by
    rw [hT]
    exact pow_ne_zero _ (inv_ne_zero (hden t ht.1).ne')
  obtain ⟨hA, hG, hΨ⟩ := tangent_equations_smooth hAvg hb ho he hg hm (l := l) hv ht₁ hT₀
  let F (p : (ℝ × ℝ) × ℝ) := coordPsi b m N p.1.2 (H p.1.1) p.2
  have hF : ContDiffAt ℝ 1 F ((l,t),ν) := by
    have hh := hΨ.comp (f := fun p : (ℝ × ℝ) × ℝ => (p.1.1,p.2,p.1.2)) ((l,t),ν)
      (by fun_prop)
    exact hh
  obtain ⟨V, hV₀, hV, _, hroot, hVder⟩ := tangent_implicit_graph hF hd hvert
  let A (p : ℝ × ℝ) := matrixTotal (refAvgHessian b m N (V p) p.2 (H p.1))
  let J (p : ℝ × ℝ) := tensorTotal (refAvgDeriv b m N (V p) p.2 4 (H p.1))
  let R (p : ℝ × ℝ) := (A p - p.2 * tangentD b m p.2) / (V p * tangentD b m p.2 ^ 2)
  let G' (p : ℝ × ℝ) := J p / (6 * (V p) ^ 2 * tangentD b m p.2 ^ 4)
  have hD₀ : 0 < tangentD b m t := inv_pos.mpr (hden t ht.1)
  have hRden : V (l,t) * tangentD b m t ^ 2 ≠ 0 := by rw [hV₀]; positivity
  have hGden : 6 * (V (l,t)) ^ 2 * tangentD b m t ^ 4 ≠ 0 := by rw [hV₀]; positivity
  have hDt : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => tangentD b m p.2) (l,t) := by
    apply ContDiffAt.inv (by fun_prop)
    exact (hden t ht.1).ne'
  have hpath : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => (p.1,V p,p.2)) (l,t) :=
    contDiffAt_fst.prodMk (hV.prodMk contDiffAt_snd)
  have hA' : ContDiffAt ℝ 1 A (l,t) := by
    have ha := hA
    rw [← hV₀] at ha
    have hh := ha.comp (l,t) hpath
    exact hh
  have hJ' : ContDiffAt ℝ 1 J (l,t) := by
    have hj := hG
    rw [← hV₀] at hj
    have hh := hj.comp (l,t) hpath
    exact hh
  have hR : ContDiffAt ℝ 1 R (l,t) :=
    (hA'.sub (contDiffAt_snd.mul hDt)).div (hV.mul (hDt.pow 2)) hRden
  have hG' : ContDiffAt ℝ 1 G' (l,t) :=
    hJ'.div ((contDiffAt_const.mul (hV.pow 2)).mul (hDt.pow 4)) hGden
  have hnear : ∀ᶠ p in 𝓝 (l,t), V p ∈ Ioo (1 / 2 : ℝ) 2 ∧ 0 < p.2 := by
    have hν' := hV.continuousAt.eventually (isOpen_Ioo.mem_nhds (show V (l,t) ∈ Ioo (1 / 2 : ℝ) 2 from
      hV₀.symm ▸ hν))
    have ht' := (continuous_snd.continuousAt (x := (l,t))).eventually (Ioi_mem_nhds ht.1)
    exact hν'.and ht'
  have hRfit : ∀ᶠ p in 𝓝 (l,t),
      V p * R p * tangentD b m p.2 ^ 2 = A p - p.2 * tangentD b m p.2 := by
    filter_upwards [hnear] with p hp
    have hvp : 0 < V p := (by norm_num : (0 : ℝ) < 1 / 2).trans hp.1.1
    have hdp : 0 < tangentD b m p.2 := inv_pos.mpr (hden p.2 hp.2)
    unfold R
    field_simp
  have htotal (p : ℝ × ℝ) (hp : V p ∈ Icc (1 / 2 : ℝ) 2) (htp : p.2 ∈ Ioc (0 : ℝ) 1)
      (hs : 1 ≤ p.2 * (N : ℝ) ^ 2) :
      matrixTotal (coordB b m N p.2 (H p.1) (V p)) = A p - p.2 * tangentD b m p.2 ∧
      matrixTotal (refInvDerivT b m N (V p) p.2) = tangentD b m p.2 ^ 2 ∧
      tensorTotal (quarticProfile b m N (V p) p.2) = tangentD b m p.2 ^ 4 := by
    obtain ⟨_, _, _, hP, hT, _, hQ, _⟩ := hRef b hb ho N hN m (V p) hp p.2 htp hs
    refine ⟨?_, hT, hQ⟩
    simp only [A, coordB, matrixTotal, Matrix.sub_apply, Finset.sum_sub_distrib]
    congr 1
  have hGfit (p : ℝ × ℝ) (hv : 0 < V p) (ht : 0 < p.2) :
      6 * (V p) ^ 2 * G' p * tangentD b m p.2 ^ 4 = J p := by
    have hd' : 0 < tangentD b m p.2 := inv_pos.mpr (hden p.2 ht)
    unfold G'
    field_simp
  have hfit₀ := htotal (l,t) (hV₀.symm ▸ hv) ht₁ hco.1.2.1
  have hrbase := hco.2.2.2.2.2.1
  have hGbase := hco.2.2.2.2.2.2
  rw [← hV₀, hfit₀.1, hfit₀.2.1] at hrbase
  rw [← hV₀, hfit₀.2.2] at hGbase
  have hR₀ : R (l,t) = r := by
    apply (div_eq_iff hRden).2
    simpa only [mul_assoc, mul_comm (V (l,t)) r, ← mul_assoc] using hrbase.symm
  have hG₀ : G' (l,t) = G := by
    apply (div_eq_iff hGden).2
    change 6 * (V (l,t)) ^ 2 * G * tangentD b m t ^ 4 = J (l,t) at hGbase
    rw [← hGbase]
    ring
  refine ⟨V, R, G', hV₀, hR₀, hG₀, hV, hR, hG', ?_, hRfit, ?_⟩
  · have hb' : ∀ᶠ p in 𝓝 (l,t), ContDiff ℝ 8 (H p.1) ∧
        (∀ φ, H p.1 (-φ) = H p.1 φ) ∧ IsLatticeSymmetric (H p.1) :=
      (continuous_fst.continuousAt (x := (l,t))).tendsto.eventually hbase
    filter_upwards [hnear, hroot, hRfit, hb'] with p hp hz hr hs htp htpN
    have hvp := Ioo_subset_Icc_self hp.1
    have hv₀ := (by norm_num : (0 : ℝ) < 1 / 2).trans hp.1.1
    have ht₁' : p.2 ∈ Ioc (0 : ℝ) 1 := ⟨htp.1, htp.2.trans hθ⟩
    have hi (v : ℝ) (hv : v ∈ Icc (1 / 2 : ℝ) 2) {k : ℕ} (hk : k ∈ ({2,4,6} : Finset ℕ))
        (xs : Fin k → TorusSite N) :=
      (hAvg b Q M hb ho he p.1 g hg m hm v hv p.2 ht₁' k hk xs).2.1
    have hh := htotal p hvp ht₁' htpN
    refine ⟨⟨htp, htpN, hs.1, hs.2.1, hs.2.2, fun v hv => hi v hv (by simp)⟩, hvp,
      hi (V p) hvp (by simp), hi (V p) hvp (by simp), ?_, ?_, ?_⟩
    · exact hz.trans hco.2.2.2.2.1
    · rw [hh.2.1, hh.1]
      exact hr
    · rw [hh.2.2]
      exact hGfit p hv₀ htp.1
  · intro P hP
    exact hVder (fun s => (l,s)) t P (0,1) rfl
      ((hasDerivAt_const t l).prodMk (hasDerivAt_id t)) hP

end Phi44.Proofs
