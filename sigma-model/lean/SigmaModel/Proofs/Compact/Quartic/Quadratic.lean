module

public import SigmaModel.Proofs.Compact.Quartic.Alignment
public import SigmaModel.Proofs.Compact.Quartic.Geometry
import SigmaModel.Proofs.Drift.Ward.Jets
import SigmaModel.Proofs.Bg.Lattice.Paths.Geometry
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import SigmaModel.Proofs.Bg.Gauss.Charts.Normalize

/-! The normalized quadratic subtraction for CompactQuarticJets (P2:L1021–1027). -/

@[expose] public section

namespace SigmaModel.CompactQuartic

open Compact Filter Set
open scoped Topology

noncomputable section

variable {R n : ℕ} [NeZero R]

def pairFunction (p : Amb n × Amb n) : ℝ := inner ℝ (hat p.1) (hat p.2)

def pairProjection (x y : Site R R) : Field R n →L[ℝ] (Amb n × Amb n) :=
  (ContinuousLinearMap.proj x).prod (ContinuousLinearMap.proj y)

theorem pair_smooth {p : Amb n × Amb n} (h₁ : p.1 ≠ 0) (h₂ : p.2 ≠ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) pairFunction p := by
  unfold pairFunction
  exact ((hat_smooth h₁).comp p contDiffAt_fst).inner ℝ
    ((hat_smooth h₂).comp p contDiffAt_snd)

theorem normalized_quadratic_eventually (K : Matrix (Site R R) (Site R R) ℝ)
    {p : Field R n} (hp : ∀ x, p x ≠ 0) :
    normalizedExtension (spinQuadratic K) =ᶠ[𝓝 p]
      (fun w => ∑ x, ∑ y, (K x y / 2) * pairFunction (pairProjection x y w)) := by
  have hnear (x : Site R R) : ∀ᶠ w : Field R n in 𝓝 p, w x ≠ 0 :=
    (continuous_apply x).continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds (hp x))
  filter_upwards [Filter.eventually_all.mpr hnear] with w hw
  unfold normalizedExtension
  rw [dite_eq_left hw]
  simp only [spinQuadratic, unitSpin, Finset.sum_div]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
    change K x y * inner ℝ (hat (w x)) (hat (w y)) / 2 =
      K x y / 2 * inner ℝ (hat (w x)) (hat (w y))
    ring

theorem quadratic_smooth {τ : ℝ} (K : Matrix (Site R R) (Site R R) ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension (spinQuadratic (n := n) K))
      (ambientChart (chart τ)) := by
  intro p hp
  obtain ⟨hp, _⟩ := hp
  apply ContDiffAt.contDiffWithinAt
  apply ContDiffAt.congr_of_eventuallyEq _ (normalized_quadratic_eventually K hp)
  apply ContDiffAt.sum
  intro x _
  apply ContDiffAt.sum
  intro y _
  exact ((pair_smooth (hp x) (hp y)).comp p
    (pairProjection (n := n) x y).contDiff.contDiffAt).const_smul (K x y / 2)

theorem quadratic_invariant (K : Matrix (Site R R) (Site R R) ℝ)
    (g : Amb n ≃ₗᵢ[ℝ] Amb n) (q : Config (Site R R) n) :
    spinQuadratic K (rotConfig g q) = spinQuadratic K q := by
  simp [spinQuadratic, rotConfig, rotSpin, g.inner_map_map]

theorem remainder_extension (K : Matrix (Site R R) (Site R R) ℝ)
    (U : Config (Site R R) n → ℝ) :
    normalizedExtension (remainder K U) =
      normalizedExtension U - normalizedExtension (spinQuadratic K) := by
  funext p
  unfold normalizedExtension
  by_cases h : ∀ x, p x ≠ 0
  · rw [dite_eq_left h, Pi.sub_apply, dite_eq_left h, dite_eq_left h]
    rfl
  · rw [dite_eq_right h, Pi.sub_apply, dite_eq_right h, dite_eq_right h, sub_zero]

theorem remainder_smooth {τ C c : ℝ} {U : Config (Site R R) n → ℝ}
    (hU : IsRegularEnergy τ C c U) (K : Matrix (Site R R) (Site R R) ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension (remainder K U)) (ambientChart (chart τ)) := by
  rw [remainder_extension]
  exact hU.1.sub (quadratic_smooth K)

theorem remainder_invariant {τ C c : ℝ} {U : Config (Site R R) n → ℝ}
    (hU : IsRegularEnergy τ C c U) (K : Matrix (Site R R) (Site R R) ℝ)
    (g : Amb n ≃ₗᵢ[ℝ] Amb n) (q : Config (Site R R) n) (hq : q ∈ chart τ) :
    remainder K U (rotConfig g q) = remainder K U q := by
  simp [remainder, hU.2.1 g q hq, quadratic_invariant]

theorem quadratic_jet_sum (K : Matrix (Site R R) (Site R R) ℝ)
    (q : Config (Site R R) n) (m : ℕ) (I : Fin m → Site R R) (v : Fin m → Amb n) :
    jet (spinQuadratic K) q I v =
      ∑ x, ∑ y, (K x y / 2) * iteratedFDeriv ℝ m pairFunction
        ((q x : Amb n), (q y : Amb n))
        (fun i => pairProjection x y (Pi.single (I i) (v i))) := by
  let p : Field R n := fun x => q x
  let a : Fin m → Field R n := fun i => Pi.single (I i) (v i)
  let f (x y : Site R R) (w : Field R n) :=
    (K x y / 2) • pairFunction (pairProjection x y w)
  have hf (x y : Site R R) : ContDiffAt ℝ m (f x y) p :=
    (((pair_smooth (spin_ne_zero (q x)) (spin_ne_zero (q y))).comp p
      (pairProjection (n := n) x y).contDiff.contDiffAt).const_smul
      (K x y / 2)).of_le (by simp)
  unfold jet
  change iteratedFDeriv ℝ m (normalizedExtension (spinQuadratic K)) p a = _
  rw [((normalized_quadratic_eventually K (fun x => spin_ne_zero (q x))).iteratedFDeriv
    ℝ m).eq_of_nhds]
  change iteratedFDeriv ℝ m (fun w => ∑ x, ∑ y, f x y w) p a = _
  rw [iteratedFDeriv_fun_sum_apply (fun x _ => ContDiffAt.sum fun y _ => hf x y)]
  simp only [sum_apply]
  apply Finset.sum_congr rfl
  intro x _
  rw [iteratedFDeriv_fun_sum_apply (fun y _ => hf x y)]
  simp only [sum_apply]
  apply Finset.sum_congr rfl
  intro y _
  unfold f
  rw [iteratedFDeriv_const_smul_apply' (a := K x y / 2)]
  · change ((K x y / 2) • iteratedFDeriv ℝ m
        (pairFunction ∘ pairProjection x y) p) a = _
    rw [DriftWard.iterated_linear_precomp (pairProjection x y)]
    · rfl
    · exact (pair_smooth (spin_ne_zero (q x)) (spin_ne_zero (q y))).of_le (by simp)
  · exact ((pair_smooth (spin_ne_zero (q x)) (spin_ne_zero (q y))).comp p
      (pairProjection (n := n) x y).contDiff.contDiffAt).of_le (by simp)

omit [NeZero R] in
theorem pairProjection_single_zero (x y i : Site R R) (v : Amb n)
    (hx : x ≠ i) (hy : y ≠ i) :
    pairProjection x y (Pi.single i v) = 0 := by
  ext <;> simp [pairProjection, hx, hy]

omit [NeZero R] in
theorem pairJet_zero (q : Config (Site R R) n) {m : ℕ}
    (I : Fin m → Site R R) (v : Fin m → Amb n)
    (x y : Site R R) (j : Fin m) (hx : x ≠ I j) (hy : y ≠ I j) :
    iteratedFDeriv ℝ m pairFunction ((q x : Amb n), (q y : Amb n))
      (fun i => pairProjection x y (Pi.single (I i) (v i))) = 0 :=
  ContinuousMultilinearMap.map_coord_zero _ j (pairProjection_single_zero _ _ _ _ hx hy)

theorem hat_fderiv_unit (e : Sph n) :
    fderiv ℝ hat (e : Amb n) = tangentProjection e := by
  let N : Amb n → ℝ := fun a => ‖a‖ ^ 2
  have hN := (hasFDerivAt_id (e : Amb n)).norm_sq
  have hN1 : N e = 1 := by simp [N]
  have hroot := (Real.hasDerivAt_sqrt (x := N e)
    (by rw [hN1]; norm_num)).comp_hasFDerivAt (e : Amb n) hN
  have hnorm : HasFDerivAt (fun a : Amb n => ‖a‖) (innerSL ℝ (e : Amb n)) e := by
    convert hroot using 1
    · funext a
      simp [N]
    · ext a
      norm_num [N, ContinuousLinearMap.comp_apply]
      ring
  have hinv := (hasDerivAt_inv (x := ‖(e : Amb n)‖)
    (by simp)).comp_hasFDerivAt (e : Amb n) hnorm
  have hh := hinv.smul (hasFDerivAt_id (e : Amb n))
  change fderiv ℝ (((fun y : ℝ => y⁻¹) ∘ (norm : Amb n → ℝ)) • id) (e : Amb n) = _
  rw [hh.fderiv]
  ext a
  simp [tangentProjection, sub_eq_add_neg]

theorem pair_hessian {e : Sph n} (x y : Site R R) (v w : Field R n) :
    iteratedFDeriv ℝ 2 (pairFunction ∘ pairProjection x y) (aligned e) ![v,w] =
      -inner ℝ (tangentProjection e (v x - v y)) (tangentProjection e (w x - w y)) := by
  let p : Field R n := aligned e
  let a (i : Site R R) (z : Field R n) := hat (z i)
  let g (z : Field R n) := a x z - a y z
  have ha (i : Site R R) : ContDiffAt ℝ 2 (a i) p :=
    ((hat_smooth (spin_ne_zero e)).comp p
      (ContinuousLinearMap.proj (R := ℝ) i).contDiff.contDiffAt).of_le (by simp)
  have hg : ContDiffAt ℝ 2 g p := (ha x).sub (ha y)
  have hz : g p = 0 := sub_self _
  have heq : pairFunction ∘ pairProjection x y =ᶠ[𝓝 p]
      (fun _ => 1) - fun z => (1 / 2 : ℝ) • ‖g z‖ ^ 2 := by
    have hnear (i : Site R R) : ∀ᶠ z : Field R n in 𝓝 p, z i ≠ 0 :=
      (continuous_apply i).continuousAt.preimage_mem_nhds
        (isOpen_ne.mem_nhds (spin_ne_zero e))
    filter_upwards [hnear x, hnear y] with z hx hy
    have hnx : ‖hat (z x)‖ = 1 := spin_norm (unitSpin (z x) hx)
    have hny : ‖hat (z y)‖ = 1 := spin_norm (unitSpin (z y) hy)
    change inner ℝ (hat (z x)) (hat (z y)) =
      1 - (1 / 2 : ℝ) * ‖hat (z x) - hat (z y)‖ ^ 2
    rw [norm_sub_sq_real, hnx, hny]
    ring
  have hda (i : Site R R) (u : Field R n) :
      fderiv ℝ (a i) p u = tangentProjection e (u i) := by
    let L : Field R n →L[ℝ] Amb n := ContinuousLinearMap.proj i
    change fderiv ℝ (hat ∘ L) p u = _
    rw [fderiv_comp p ((hat_smooth (spin_ne_zero e)).differentiableAt (by simp))
        L.differentiableAt]
    rw [L.fderiv, show L p = (e : Amb n) from rfl, hat_fderiv_unit]
    rfl
  have hd (u : Field R n) : fderiv ℝ g p u = tangentProjection e (u x - u y) := by
    change fderiv ℝ (a x - a y) p u = _
    rw [fderiv_sub ((ha x).differentiableAt (by norm_num))
      ((ha y).differentiableAt (by norm_num))]
    simp only [sub_apply, hda, map_sub]
  change iteratedFDeriv ℝ 2 (pairFunction ∘ pairProjection x y) p ![v,w] = _
  have hgsq : ContDiffAt ℝ 2 (fun z => ‖g z‖ ^ 2) p := by
    simpa only [real_inner_self_eq_norm_sq] using hg.inner ℝ hg
  rw [(heq.iteratedFDeriv ℝ 2).eq_of_nhds,
    iteratedFDeriv_sub_apply contDiffAt_const (hgsq.const_smul _),
    iteratedFDeriv_const_of_ne (by decide : 2 ≠ 0), Pi.zero_apply, zero_sub,
    iteratedFDeriv_const_smul_apply' hgsq]
  simp only [neg_apply, smul_apply, smul_eq_mul]
  rw [hessian_norm_sq_zero hg hz v w, hd, hd]
  ring

theorem quadratic_hessian_offdiag (K : Matrix (Site R R) (Site R R) ℝ)
    (e : Sph n) (i j : Site R R) (hij : i ≠ j) (v w : Bg.SpinTangent e) :
    jet (spinQuadratic K) (fun _ => e) ![i,j] ![(v : Amb n),(w : Amb n)] =
      (K i j + K j i) / 2 * inner ℝ (v : Amb n) (w : Amb n) := by
  rw [quadratic_jet_sum]
  let a : Field R n := Pi.single i (v : Amb n)
  let b : Field R n := Pi.single j (w : Amb n)
  have he (x y : Site R R) :
      iteratedFDeriv ℝ 2 pairFunction ((e : Amb n), (e : Amb n))
        (fun k => pairProjection x y
          (Pi.single (![i,j] k) (![↑v,↑w] k : Amb n))) =
        -inner ℝ (a x - a y) (b x - b y) := by
    have h := pair_hessian (e := e) x y a b
    rw [DriftWard.iterated_linear_precomp (pairProjection x y)
      (f := pairFunction) (x := aligned e) ((pair_smooth (spin_ne_zero e)
        (spin_ne_zero e)).of_le (by simp)),
      ContinuousMultilinearMap.compContinuousLinearMap_apply] at h
    have ha (x : Site R R) : tangentProjection e (a x) = a x := by
      by_cases hx : x = i <;> simp [a, hx, tangentProjection_tangent]
    have hb (x : Site R R) : tangentProjection e (b x) = b x := by
      by_cases hx : x = j <;> simp [b, hx, tangentProjection_tangent]
    rw [map_sub, map_sub, ha, ha, hb, hb] at h
    have hargs : (fun k => pairProjection x y (![a,b] k)) =
        fun k => pairProjection x y
          (Pi.single (![i,j] k) (![↑v,↑w] k : Amb n)) := by
      funext k
      fin_cases k <;> rfl
    rw [hargs] at h
    exact h
  simp only [he]
  have hterm (x y : Site R R) :
      -inner ℝ (a x - a y) (b x - b y) =
        (if x = i ∧ y = j then inner ℝ (v : Amb n) (w : Amb n) else 0) +
        (if x = j ∧ y = i then inner ℝ (v : Amb n) (w : Amb n) else 0) := by
    by_cases hx : x = i <;> by_cases hx' : x = j <;>
      by_cases hy : y = i <;> by_cases hy' : y = j <;>
      simp_all [a, b, Pi.single_apply, inner_sub_left, inner_sub_right]
  simp only [hterm, mul_add, Finset.sum_add_distrib]
  simp [ite_and, mul_ite]
  ring

theorem remainder_jet_sub {τ C c : ℝ} {U : Config (Site R R) n → ℝ}
    (hU : IsRegularEnergy τ C c U) (K : Matrix (Site R R) (Site R R) ℝ)
    {q : Config (Site R R) n} (hq : q ∈ chart τ)
    {m : ℕ} (I : Fin m → Site R R) (v : Fin m → Amb n) :
    jet (remainder K U) q I v = jet U q I v - jet (spinQuadratic K) q I v := by
  unfold jet
  rw [remainder_extension, iteratedFDeriv_sub_apply
    ((smooth_at_config hU.1 hq).of_le (by simp))
    ((smooth_at_config (quadratic_smooth K) hq).of_le (by simp))]
  rfl

theorem tangent_hessian_offdiag_zero {τ C c : ℝ} {U : Config (Site R R) n → ℝ}
    (hU : IsRegularEnergy τ C c U) {K : Matrix (Site R R) (Site R R) ℝ}
    (hK : IsScalarHessian U K) (hτ : 0 < τ) (e : Sph n)
    (x y : Site R R) (hxy : x ≠ y) (v w : Bg.SpinTangent e) :
    jet (remainder K U) (fun _ => e) ![x,y] ![(v : Amb n),(w : Amb n)] = 0 := by
  have hq := aligned_mem_chart (R := R) e hτ
  have hs := (smooth_at_config hU.1 hq).isSymmSndFDerivAt (by norm_num)
  have hsym := hK e x y v w
  have hsym' := hK e y x w v
  have h := hs.iteratedFDeriv_cons (v := Pi.single x (v : Amb n))
    (w := Pi.single y (w : Amb n))
  have he : K x y * inner ℝ (v : Amb n) (w : Amb n) =
      K y x * inner ℝ (v : Amb n) (w : Amb n) := by
    rw [← hsym, real_inner_comm, ← hsym']
    unfold jet
    have hargs (i j : Site R R) (a b : Amb n) :
        (fun k => (Pi.single (![i,j] k) (![a,b] k) : Field R n)) =
          ![Pi.single i a, Pi.single j b] := by
      funext k
      fin_cases k <;> rfl
    rw [hargs, hargs]
    exact h
  rw [remainder_jet_sub hU K hq, hsym, quadratic_hessian_offdiag K e x y hxy]
  linarith

theorem remainder_aligned_flat {τ C c : ℝ} {U : Config (Site R R) n → ℝ}
    (hU : IsRegularEnergy τ C c U) {K : Matrix (Site R R) (Site R R) ℝ}
    (hK : IsScalarHessian U K) (hτ : 0 < τ) (e : Sph n)
    (m : ℕ) (hm : 1 ≤ m) (hm' : m ≤ 3) :
    iteratedFDeriv ℝ m (normalizedExtension (remainder K U)) (aligned e) = 0 := by
  apply aligned_flat_of_tangent (remainder_smooth hU K) (remainder_invariant hU K)
    hτ _ e m hm hm'
  intro p x y v w
  by_cases hxy : x = y
  · subst y
    let H := iteratedFDeriv ℝ 2 (normalizedExtension (remainder K U)) (aligned p)
    have hh := hessian_constant_slot (remainder_smooth hU K) (remainder_invariant hU K)
      hτ p (v : Amb n) (Pi.single x (w : Amb n))
    have hsum : (fun _ : Site R R => (v : Amb n)) = ∑ z, Pi.single z (v : Amb n) := by
      funext z
      simp
    rw [hsum] at hh
    change H ![∑ z, Pi.single z (v : Amb n), Pi.single x (w : Amb n)] = 0 at hh
    let L : Field R n →L[ℝ] ℝ :=
      (fderiv ℝ (fderiv ℝ (normalizedExtension (remainder K U))) (aligned p)).flip
        (Pi.single x (w : Amb n))
    have h := map_sum L (fun z : Site R R => (Pi.single z (v : Amb n) : Field R n))
      Finset.univ
    have hjet (z : Site R R) :
        jet (remainder K U) (fun _ => p) ![z,x] ![(v : Amb n),(w : Amb n)] =
          H ![Pi.single z (v : Amb n), Pi.single x (w : Amb n)] := by
      unfold jet
      congr 1
      funext k
      fin_cases k <;> rfl
    have h' (a : Field R n) : H ![a, Pi.single x (w : Amb n)] = L a := by
      simp [H, L, iteratedFDeriv_two_apply]
    simp only [h'] at hh
    rw [h, Finset.sum_eq_single x] at hh
    · rw [← h'] at hh
      rw [hjet]
      exact hh
    · intro z _ hz
      rw [← h', ← hjet]
      exact tangent_hessian_offdiag_zero hU hK hτ p z x hz v w
    · simp
  · exact tangent_hessian_offdiag_zero hU hK hτ p x y hxy v w

theorem pairJet_uniform (n : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ (e e' : Sph n) (m : ℕ), m ≤ 4 →
      ∀ (a : Fin m → Amb n × Amb n), (∀ j, ‖a j‖ ≤ 1) →
        |iteratedFDeriv ℝ m pairFunction ((e : Amb n), (e' : Amb n)) a| ≤ B := by
  let S : Set (Amb n × Amb n) := Metric.sphere 0 1 ×ˢ Metric.sphere 0 1
  have hS : IsCompact S := (isCompact_sphere (0 : Amb n) 1).prod (isCompact_sphere (0 : Amb n) 1)
  have hc (m : ℕ) : ContinuousOn (iteratedFDeriv ℝ m (pairFunction (n := n))) S := by
    intro p hp
    have hn₁ : ‖p.1‖ = 1 := by simpa using hp.1
    have hn₂ : ‖p.2‖ = 1 := by simpa using hp.2
    have h₁ : p.1 ≠ 0 := by intro h; simp [h] at hn₁
    have h₂ : p.2 ≠ 0 := by intro h; simp [h] at hn₂
    exact ((pair_smooth h₁ h₂).continuousAt_iteratedFDeriv (by simp)).continuousWithinAt
  choose A hA using fun m : ℕ => hS.exists_bound_of_continuousOn (hc m)
  let B := 1 + ∑ m ∈ Finset.range 5, |A m|
  refine ⟨B, by dsimp [B]; positivity, ?_⟩
  intro e e' m hm a ha
  have hp : ((e : Amb n), (e' : Amb n)) ∈ S := ⟨e.property, e'.property⟩
  calc
    _ ≤ ‖iteratedFDeriv ℝ m pairFunction ((e : Amb n), (e' : Amb n))‖ * ∏ j, ‖a j‖ :=
      ContinuousMultilinearMap.le_opNorm _ _
    _ ≤ ‖iteratedFDeriv ℝ m pairFunction ((e : Amb n), (e' : Amb n))‖ * 1 := by
      gcongr
      exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun j _ => ha j)
    _ ≤ B := by
      rw [mul_one]
      have h := Finset.single_le_sum (f := fun m => |A m|)
        (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr (by omega : m < 5))
      have h' := hA m _ hp
      dsimp [B]
      linarith [le_abs_self (A m)]

omit [NeZero R] in
theorem pairProjection_single_norm (x y i : Site R R) (v : Amb n) (hv : ‖v‖ ≤ 1) :
    ‖pairProjection x y (Pi.single i v)‖ ≤ 1 := by
  change max ‖(Pi.single i v : Field R n) x‖ ‖(Pi.single i v : Field R n) y‖ ≤ 1
  apply max_le <;> simp only [Pi.single_apply] <;> split <;> simp_all

private theorem quadratic_jets_bound {B M Cstar a : ℝ}
    (hB : 0 < B) (hM : ∀ o : Site R R, ∑ y, Real.exp (-a * siteDist o y) ≤ M)
    (ha : 0 < a) (hC : 0 < Cstar)
    (hpair : ∀ (e e' : Sph n) (m : ℕ), m ≤ 4 →
      ∀ (a : Fin m → Amb n × Amb n), (∀ j, ‖a j‖ ≤ 1) →
        |iteratedFDeriv ℝ m pairFunction ((e : Amb n), (e' : Amb n)) a| ≤ B)
    (K : Matrix (Site R R) (Site R R) ℝ)
    (hK : ∀ x y, |K x y| ≤ Cstar * Real.exp (-2 * a * siteDist x y))
    (q : Config (Site R R) n) (m : ℕ) (hm : 1 ≤ m) (hm' : m ≤ 4)
    (I : Fin m → Site R R) (v : Fin m → Amb n) (hv : ∀ j, ‖v j‖ ≤ 1) :
    |jet (spinQuadratic K) q I v| ≤ B * Cstar * M * Real.exp (-a * diameter I) := by
  let o := I ⟨0, hm⟩
  let f (x y : Site R R) :=
    (K x y / 2) * iteratedFDeriv ℝ m pairFunction ((q x : Amb n), (q y : Amb n))
      (fun i => pairProjection x y (Pi.single (I i) (v i)))
  rw [quadratic_jet_sum]
  change |∑ x, ∑ y, f x y| ≤ _
  have hb := pair_sum_bound f o (B := B * Cstar / 2 * Real.exp (-a * diameter I))
    (hB := by positivity) (hM o) (a := a)
  refine (hb (fun x y => ?_) (fun x y hx hy => ?_)).trans_eq (by ring)
  · by_cases h : ∀ j, I j = x ∨ I j = y
    · have hd := diameter_pair I x y h
      have hp := hpair (q x) (q y) m hm' _ (fun j =>
        pairProjection_single_norm x y (I j) (v j) (hv j))
      unfold f
      rw [abs_mul, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      calc
        _ ≤ Cstar * Real.exp (-2 * a * siteDist x y) / 2 * B := by
          gcongr
          exact hK x y
        _ ≤ B * Cstar / 2 * Real.exp (-a * diameter I) *
            Real.exp (-a * siteDist x y) := by
          rw [mul_assoc (B * Cstar / 2), ← Real.exp_add]
          have hdx : (diameter I : ℝ) ≤ siteDist x y := by exact_mod_cast hd
          have he : Real.exp (-2 * a * siteDist x y) ≤
              Real.exp (-a * diameter I + -a * siteDist x y) := by
            apply Real.exp_le_exp.mpr
            nlinarith
          calc
            _ = B * Cstar / 2 * Real.exp (-2 * a * siteDist x y) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left he (by positivity)
    · push Not at h
      obtain ⟨j, hx, hy⟩ := h
      dsimp only [f]
      rw [pairJet_zero q I v x y j (Ne.symm hx) (Ne.symm hy), mul_zero, abs_zero]
      positivity
  · dsimp only [f]
    rw [pairJet_zero q I v x y ⟨0, hm⟩ hx hy, mul_zero]

private theorem quadratic_jets_locality {B M Cstar a : ℝ}
    (hB : 0 < B) (hM : ∀ o : Site R R, ∑ y, Real.exp (-a * siteDist o y) ≤ M)
    (ha : 0 < a) (hC : 0 < Cstar)
    (hpair : ∀ (e e' : Sph n) (m : ℕ), m ≤ 4 →
      ∀ (a : Fin m → Amb n × Amb n), (∀ j, ‖a j‖ ≤ 1) →
        |iteratedFDeriv ℝ m pairFunction ((e : Amb n), (e' : Amb n)) a| ≤ B)
    (K : Matrix (Site R R) (Site R R) ℝ)
    (hK : ∀ x y, |K x y| ≤ Cstar * Real.exp (-2 * a * siteDist x y))
    (q q' : Config (Site R R) n) (m : ℕ) (hm' : m ≤ 3)
    (I : Fin m → Site R R) (v : Fin m → Amb n) (hv : ∀ j, ‖v j‖ ≤ 1)
    (j : Fin m) (s : ℕ) (hagree : ∀ x, siteDist x (I j) ≤ s → q x = q' x) :
    |jet (spinQuadratic K) q I v - jet (spinQuadratic K) q' I v| ≤
      2 * B * Cstar * M * Real.exp (-a * s) := by
  let p (q : Config (Site R R) n) (x y : Site R R) :=
    iteratedFDeriv ℝ m pairFunction ((q x : Amb n), (q y : Amb n))
      (fun i => pairProjection x y (Pi.single (I i) (v i)))
  let f (x y : Site R R) := (K x y / 2) * (p q x y - p q' x y)
  have he : (∑ x, ∑ y, (K x y / 2) * p q x y) -
      (∑ x, ∑ y, (K x y / 2) * p q' x y) = ∑ x, ∑ y, f x y := by
    simp only [f, mul_sub, Finset.sum_sub_distrib]
  rw [quadratic_jet_sum, quadratic_jet_sum]
  change |(∑ x, ∑ y, (K x y / 2) * p q x y) -
    (∑ x, ∑ y, (K x y / 2) * p q' x y)| ≤ _
  rw [he]
  have hzero (x y : Site R R) (hx : x ≠ I j) (hy : y ≠ I j) : f x y = 0 := by
    simp only [f, p, pairJet_zero q I v x y j hx hy, pairJet_zero q' I v x y j hx hy,
      sub_self, mul_zero]
  refine (pair_sum_bound f (I j) (B := B * Cstar * Real.exp (-a * s))
    (by positivity) (hM (I j)) (fun x y => ?_) hzero).trans_eq (by ring)
  by_cases hnear : siteDist x y ≤ s
  · by_cases hx : x = I j
    · have hy : siteDist y (I j) ≤ s := by rw [← hx, Bg.PathGeometry.dist_comm]; exact hnear
      have hx' : siteDist x (I j) ≤ s := by
        rw [(Bg.PathGeometry.dist_zero_iff _ _).mpr hx]
        exact Nat.zero_le _
      simp only [f, p, hagree x hx', hagree y hy, sub_self, mul_zero, abs_zero]
      positivity
    · by_cases hy : y = I j
      · have hx' : siteDist x (I j) ≤ s := by simpa only [hy] using hnear
        have hy' : siteDist y (I j) ≤ s := by
          rw [(Bg.PathGeometry.dist_zero_iff _ _).mpr hy]
          exact Nat.zero_le _
        simp only [f, p, hagree x hx', hagree y hy', sub_self, mul_zero, abs_zero]
        positivity
      · rw [hzero x y hx hy, abs_zero]
        positivity
  · have hp (r : Config (Site R R) n) : |p r x y| ≤ B :=
      hpair (r x) (r y) m (by omega) _ (fun k =>
        pairProjection_single_norm x y (I k) (v k) (hv k))
    have hdiff : |p q x y - p q' x y| ≤ 2 * B :=
      (by
        have h := abs_sub_le (p q x y) 0 (p q' x y)
        simp only [sub_zero, zero_sub, abs_neg] at h
        linarith [hp q, hp q'])
    unfold f
    rw [abs_mul, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    calc
      _ ≤ (Cstar * Real.exp (-2 * a * siteDist x y) / 2) * (2 * B) := by
        gcongr
        exact hK x y
      _ ≤ B * Cstar * Real.exp (-a * s) * Real.exp (-a * siteDist x y) := by
        rw [mul_assoc (B * Cstar), ← Real.exp_add]
        have hh : (s : ℝ) ≤ siteDist x y := by exact_mod_cast (Nat.le_of_lt (lt_of_not_ge hnear))
        calc
          _ = B * Cstar * Real.exp (-2 * a * siteDist x y) := by ring
          _ ≤ _ := by
            gcongr
            nlinarith

theorem remainder_regular (n : ℕ) {C c Cstar csp : ℝ}
    (hC : 0 < C) (hc : 0 < c) (hCs : 0 < Cstar) (hcsp : 0 < csp) :
    ∃ B a : ℝ, 0 < B ∧ 0 < a ∧
      ∀ (R : ℕ) [NeZero R] (τ : ℝ) (U : Config (Site R R) n → ℝ)
        (K : Matrix (Site R R) (Site R R) ℝ),
      IsRegularEnergy τ C c U →
      (∀ x y, |K x y| ≤ Cstar * Real.exp (-2 * csp * siteDist x y)) →
      IsRegularEnergy τ B a (remainder K U) := by
  obtain ⟨B, hB, hpair⟩ := pairJet_uniform n
  obtain ⟨M, hM, hmass⟩ := exp_mass hcsp
  refine ⟨C + 2 * B * Cstar * M, min c csp, by positivity, lt_min hc hcsp, ?_⟩
  intro R _ τ U K hU hK
  refine ⟨remainder_smooth hU K, remainder_invariant hU K, ?_, ?_⟩
  · intro q hq m hm hm' I v hv
    rw [remainder_jet_sub hU K hq]
    have habs := abs_sub_le (jet U q I v) 0 (jet (spinQuadratic K) q I v)
    simp only [sub_zero, zero_sub, abs_neg] at habs
    refine habs.trans ?_
    have hu := hU.2.2.1 q hq m hm hm' I v hv
    have hq := quadratic_jets_bound hB (hmass R) hcsp hCs hpair K hK q m hm hm' I v hv
    have h₁ : Real.exp (-c * diameter I) ≤ Real.exp (-min c csp * diameter I) := by
      gcongr
      exact min_le_left _ _
    have h₂ : Real.exp (-csp * diameter I) ≤ Real.exp (-min c csp * diameter I) := by
      gcongr
      exact min_le_right _ _
    rw [add_mul]
    apply add_le_add
    · exact hu.trans (mul_le_mul_of_nonneg_left h₁ hC.le)
    · refine (hq.trans (mul_le_mul_of_nonneg_left h₂ (by positivity))).trans ?_
      apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
      linarith [show 0 ≤ B * Cstar * M by positivity]
  · intro q hq q' hq' m hm hm' I v hv j s hagree
    rw [remainder_jet_sub hU K hq, remainder_jet_sub hU K hq']
    rw [show (jet U q I v - jet (spinQuadratic K) q I v) -
        (jet U q' I v - jet (spinQuadratic K) q' I v) =
        (jet U q I v - jet U q' I v) -
        (jet (spinQuadratic K) q I v - jet (spinQuadratic K) q' I v) by ring]
    have habs := abs_sub_le (jet U q I v - jet U q' I v) 0
      (jet (spinQuadratic K) q I v - jet (spinQuadratic K) q' I v)
    simp only [sub_zero, zero_sub, abs_neg] at habs
    refine habs.trans ?_
    have hu := hU.2.2.2 q hq q' hq' m hm hm' I v hv j s hagree
    have hq := quadratic_jets_locality hB (hmass R) hcsp hCs hpair K hK q q' m hm'
      I v hv j s hagree
    rw [add_mul]
    apply add_le_add
    · refine hu.trans (mul_le_mul_of_nonneg_left ?_ hC.le)
      gcongr
      exact min_le_left _ _
    · refine hq.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      gcongr
      exact min_le_right _ _

end

end SigmaModel.CompactQuartic

