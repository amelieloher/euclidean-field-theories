module

public import SigmaModel.Defs.Loc.Action
public import SigmaModel.Proofs.Obs.Jets.AmbientSmooth
public import SigmaModel.Proofs.Obs.Jets.SpinJetOfRotationDeriv
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Ambient derivatives of the smooth coefficients in the frozen exponent for
`LocDerivativeNear` (L2886–L2889 and L3002). -/

public section

open Filter
open scoped Topology

namespace SigmaModel.LocNear

open Classical in
private noncomputable def sphereRead {G : Type*} {n : ℕ} (q : Config G n)
    (p : G → Amb n) : Config G n := fun x =>
  if h : p x ∈ Metric.sphere (0 : Amb n) 1 then ⟨p x, h⟩ else q x

private theorem sphereRead_ambient {G : Type*} {n : ℕ} (q p : Config G n) :
    sphereRead q (Bg.ambientConfig p) = p := by
  funext x
  unfold sphereRead
  rw [dite_eq_left (show Bg.ambientConfig p x ∈ Metric.sphere 0 1 from (p x).property)]
  rfl

private theorem derivative_budget {G : Type} [Fintype G] [AddCommGroup G] {n r : ℕ}
    (T : Periods G) (o : G) (Y : Finset (EdgeOf G)) (F : Config G n → ℝ)
    (q : Config G n) {u N : ℝ} (hu : 0 < u) (hq : ∀ e ∈ Y, ‖T.diff q e‖ < 4 * u)
    (hjet : T.JetLe r u o Y F N) :
    ∀ m ≤ r, ∀ A : Fin m → G → Skew n,
      (∀ j x v, ‖Matrix.toEuclideanLin (A j x : Matrix (Fin n) (Fin n) ℝ) v‖ ≤ u * ‖v‖) →
      |iteratedFDeriv ℝ m (fun z => F (rotateSpins A z q)) 0 (fun j => Pi.single j 1)| ≤ N := by
  obtain ⟨a, ha, hb⟩ := hjet
  have hwidth (x : G) : u ≤ u * (1 + (T.graphDist x o : ℝ)) ^ 8 := by
    apply le_mul_of_one_le_right hu.le
    exact one_le_pow₀ (le_add_of_nonneg_right (Nat.cast_nonneg _))
  have hnon (m : ℕ) (hm : m ∈ Finset.range (r + 1)) : 0 ≤ a m := by
    have h := hb m (by simpa using hm) q hq (fun _ _ => (0 : Skew n)) (by
      intro j x v
      simp [show 0 ≤ u * (1 + (T.graphDist x o : ℝ)) ^ 8 * ‖v‖ by positivity])
    exact (norm_nonneg _).trans h
  intro m hm A hA
  have h := hb m hm q hq A (fun j x v =>
    (hA j x v).trans (mul_le_mul_of_nonneg_right (hwidth x) (norm_nonneg _)))
  exact h.trans ((Finset.single_le_sum hnon (Finset.mem_range.mpr (by omega))).trans ha)

theorem smooth_term_ambient (r : ℕ) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {G : Type} [Fintype G] [AddCommGroup G] {n : ℕ}
      (T : Periods G) (o : G) (Y : Finset (EdgeOf G)) (F : Config G n → ℝ)
      (q : Config G n) (u N : ℝ), 0 < u → u ≤ 1 → (∀ e ∈ Y, ‖T.diff q e‖ < 4 * u) →
      T.JetLe r u o Y F N →
      (∀ (m : ℕ) (A : Fin m → G → Skew n),
        ContDiffAt ℝ r (fun z : Fin m → ℝ => F (rotateSpins A z q)) 0) →
      ∃ f : (G → Amb n) → ℝ, (∀ p, f (Bg.ambientConfig p) = F p) ∧
        ContDiffAt ℝ r f (Bg.ambientConfig q) ∧
        ∀ j ≤ r, ‖iteratedFDeriv ℝ j f (Bg.ambientConfig q)‖ ≤ C * N * u⁻¹ ^ j := by
  obtain ⟨C, hC, hspin⟩ := SpinJetOfRotationDeriv.proof r
  refine ⟨C * r.factorial, by positivity, ?_⟩
  intro G _ _ n T o Y F q u N hu hu1 hq hj hs
  let H := F ∘ sphereRead q
  let g := H ∘ Bg.moveSpins (fun _ : G => u) q
  have hE (m : ℕ) (A : Fin m → G → Skew n) (z : Fin m → ℝ) :
      H (fun x => (rotateSpins A z q x : Amb n)) = F (rotateSpins A z q) :=
    congrArg F (sphereRead_ambient q (rotateSpins A z q))
  have hg : ContDiffAt ℝ r g 0 := (AmbientSmooth.proof r (fun _ : G => u) q H
    (fun _ => hu)).2 (fun m A => by simpa only [hE] using hs m A)
  have hJ := hspin (fun _ : G => u) 1 N q H le_rfl (fun _ => ⟨hu, hu1⟩) hg
    (fun m hm A hA => by
      simpa only [hE] using derivative_budget T o Y F q hu hq hj m hm A hA)
  rw [one_pow, mul_one] at hJ
  let L : (G → Amb n) →L[ℝ] (G → Amb n) := u⁻¹ • ContinuousLinearMap.id ℝ _
  let f := fun p => g (L (p - Bg.ambientConfig q))
  refine ⟨f, ?_, ?_, ?_⟩
  · intro p
    have he : Bg.moveSpins (fun _ : G => u) q (L (Bg.ambientConfig p - Bg.ambientConfig q)) =
        Bg.ambientConfig p := by
      funext x
      simp [L, Bg.moveSpins, Bg.ambientConfig, smul_smul, hu.ne', Bg.normalizeVector]
    simp only [f, g, Function.comp_apply, he, H, sphereRead_ambient]
  · let a := fun p => L (p - Bg.ambientConfig q)
    have ha : ContDiff ℝ r a := L.contDiff.comp (contDiff_id.sub contDiff_const)
    have h0 : ContDiffAt ℝ r g (a (Bg.ambientConfig q)) := by simpa [a] using hg
    exact h0.comp _ ha.contDiffAt
  · intro j hjr
    have hjg : ‖iteratedFDeriv ℝ j g 0‖ ≤ r.factorial * (C * N) := by
      have hh := Finset.single_le_sum
        (f := fun k : ℕ => (k.factorial : ℝ)⁻¹ * ‖iteratedFDeriv ℝ k g 0‖)
        (s := Finset.range (r + 1)) (fun k _ => by positivity)
        (Finset.mem_range.mpr (by omega : j < r + 1))
      have hh' := hh.trans hJ
      have hx := (inv_mul_le_iff₀ (show (0 : ℝ) < j.factorial by positivity)).mp hh'
      have hCN : 0 ≤ C * N := nonneg_of_mul_nonneg_right
        ((norm_nonneg _).trans hx) (by positivity)
      have hjf : (j.factorial : ℝ) ≤ r.factorial := by exact_mod_cast Nat.factorial_le hjr
      exact hx.trans (mul_le_mul_of_nonneg_right hjf hCN)
    change ‖iteratedFDeriv ℝ j (fun p => (g ∘ L) (p + -Bg.ambientConfig q))
      (Bg.ambientConfig q)‖ ≤ _
    rw [iteratedFDeriv_comp_add_right, add_neg_cancel]
    obtain ⟨s, hsn, hgs⟩ := hg.contDiffOn le_rfl (by simp)
    obtain ⟨v, hvs, hv, h0⟩ := mem_nhds_iff.mp hsn
    have hpre : IsOpen (L ⁻¹' v) := hv.preimage L.continuous
    have h0L : (0 : G → Amb n) ∈ L ⁻¹' v := by simpa using h0
    have he := L.iteratedFDerivWithin_comp_right (hgs.mono hvs) hv.uniqueDiffOn
      hpre.uniqueDiffOn h0L (i := j) (by exact_mod_cast hjr)
    rw [iteratedFDerivWithin_of_isOpen j hpre h0L,
      iteratedFDerivWithin_of_isOpen j hv h0L, map_zero] at he
    rw [he]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hL : ‖L‖ ≤ u⁻¹ := by
      simpa [L, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu.le)] using
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := G → Amb n))
          (inv_nonneg.mpr hu.le)
    have hjnon : 0 ≤ r.factorial * (C * N) := (norm_nonneg _).trans hjg
    calc
      _ ≤ (r.factorial * (C * N)) * u⁻¹ ^ j :=
        mul_le_mul hjg (pow_le_pow_left₀ (norm_nonneg _) hL _) (by positivity) hjnon
      _ = _ := by ring

end SigmaModel.LocNear
