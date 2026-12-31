module

public import SigmaModel.Proofs.Bg.Sphere.HarmonicsZonal.TensorAction
public import SigmaModel.Proofs.Bg.Sphere.HarmonicsZonal.ChartGeometry
public import SigmaModel.Proofs.Bg.Sphere.HarmonicsZonal.ZonalPolynomial

/-!
# HarmonicZonal

The stabilizer fixes a single harmonic line at L3383. Splitting the tensor slots
into longitudinal and tangential slots produces the radial monomials and the
trace recurrence of that line.
-/

public section

namespace SigmaModel.Bg

noncomputable section

open Function Finset Filter HarmonicsZonal
open scoped RealInnerProductSpace Topology

private theorem tangent_orbit {n : ℕ} (e : Sph n) (x y : SpinTangent e) (h : ‖x‖ = ‖y‖) :
    ∃ g : Amb n ≃ₗᵢ[ℝ] Amb n, g e = (e : Amb n) ∧ g (x : Amb n) = y := by
  let u : Amb n := x
  let v : Amb n := y
  let K := ℝ ∙ (u - v)
  let g := Kᗮ.reflection
  have he : (e : Amb n) ∈ Kᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_left,
      Submodule.mem_orthogonal_singleton_iff_inner_left.mp x.2,
      Submodule.mem_orthogonal_singleton_iff_inner_left.mp y.2, sub_zero]
  have hs : u + v ∈ Kᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_left, inner_add_right,
      inner_add_right, real_inner_comm u v, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    change ‖x‖ ^ 2 + ⟪u, v⟫ - (⟪u, v⟫ + ‖y‖ ^ 2) = 0
    rw [h]
    ring
  have hd : g (u - v) = -(u - v) := by
    rw [Submodule.reflection_orthogonal_apply,
      Submodule.reflection_mem_subspace_eq_self (Submodule.mem_span_singleton_self _)]
  refine ⟨g, Submodule.reflection_mem_subspace_eq_self he, ?_⟩
  have hsum : g (u + v) = u + v := Submodule.reflection_mem_subspace_eq_self hs
  apply smul_right_injective (Amb n) (show (2 : ℝ) ≠ 0 by norm_num)
  change (2 : ℝ) • g u = (2 : ℝ) • v
  rw [two_smul, two_smul]
  calc
    g u + g u = g (u + v) + g (u - v) := by rw [map_add, map_sub]; abel
    _ = v + v := by rw [hsum, hd]; abel

private def mixedSlots {n l : ℕ} (e : Sph n) (s : Finset (Fin l))
    (x : SpinTangent e) (i : Fin l) : Amb n :=
  if i ∈ s then (x : Amb n) else e

private def tangentForm {n l : ℕ} (T : SpinTensor n l) (e : Sph n) (s : Finset (Fin l)) :
    ContinuousMultilinearMap ℝ (fun _ : s => SpinTangent e) ℝ :=
  (restrictSlots (tensorForm T) s (fun _ => (e : Amb n))).compContinuousLinearMap
    (fun _ => (SpinTangent e).subtypeL)

private theorem tangentForm_apply {n l : ℕ} (T : SpinTensor n l) (e : Sph n)
    (s : Finset (Fin l)) (v : s → SpinTangent e) :
    tangentForm T e s v =
      tensorForm T (fun i => if h : i ∈ s then (v ⟨i, h⟩ : Amb n) else e) := by
  simp [tangentForm, restrictSlots_apply]

private theorem mixed_eq_tangentForm {n l : ℕ} (T : SpinTensor n l) (e : Sph n)
    (s : Finset (Fin l)) (x : SpinTangent e) :
    tensorForm T (mixedSlots e s x) = tangentForm T e s (fun _ => x) := by
  rw [tangentForm_apply]
  apply congrArg (tensorForm T)
  funext i
  unfold mixedSlots
  by_cases hi : i ∈ s <;> simp [hi]

private theorem mixed_radial {n l : ℕ} {T : SpinTensor n l}
    (e : Sph n) (hfix : ∀ g : Amb n ≃ₗᵢ[ℝ] Amb n, g e = (e : Amb n) → tensorRot g T = T)
    (s : Finset (Fin l)) (u : SpinTangent e) (hu : ‖u‖ = 1) (x : SpinTangent e) :
    tensorForm T (mixedSlots e s x) = tensorForm T (mixedSlots e s u) * ‖x‖ ^ s.card := by
  classical
  have han (y : SpinTangent e) (hy : ‖y‖ = 1) :
      tensorForm T (mixedSlots e s y) = tensorForm T (mixedSlots e s u) := by
    obtain ⟨g, hge, hgu⟩ := tangent_orbit e u y (hu.trans hy.symm)
    have hmix : g ∘ mixedSlots e s u = mixedSlots e s y := by
      funext i
      by_cases hi : i ∈ s <;> simp [mixedSlots, hi, hge, hgu]
    rw [← hmix, tensorForm_invariant e hfix g hge]
  have hscale (t : ℝ) (y : SpinTangent e) :
      tensorForm T (mixedSlots e s (t • y)) = t ^ s.card * tensorForm T (mixedSlots e s y) := by
    simp only [mixed_eq_tangentForm, (tangentForm T e s).map_smul_univ (fun _ => t),
      prod_const, card_univ,
      Fintype.card_coe, smul_eq_mul]
  by_cases hx : x = 0
  · rw [show x = (0 : ℝ) • u by simp [hx], hscale, zero_smul, norm_zero, mul_comm]
  · let y := ‖x‖⁻¹ • x
    have hnorm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    have hy : ‖y‖ = 1 := by
      change ‖‖x‖⁻¹ • x‖ = 1
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
        inv_mul_cancel₀ hnorm]
    have hxy : ‖x‖ • y = x := by
      change ‖x‖ • (‖x‖⁻¹ • x) = x
      rw [smul_smul, mul_inv_cancel₀ hnorm, one_smul]
    calc
      _ = tensorForm T (mixedSlots e s (‖x‖ • y)) := by rw [hxy]
      _ = _ := by rw [hscale, han y hy, mul_comm]

private theorem mixed_double_update {n l : ℕ} (T : SpinTensor n l) (e : Sph n)
    (s : Finset (Fin l)) (u w : SpinTangent e) (i j : s) :
    tangentForm T e s (update (update (fun _ => u) i w) j w) =
      tensorForm T (update (update (mixedSlots e s u) i.val (w : Amb n)) j.val (w : Amb n)) := by
  rw [tangentForm_apply]
  congr 1
  funext k
  by_cases hk : k ∈ s
  · simp only [hk, ↓reduceDIte, mixedSlots, ↓reduceIte, update_apply, Subtype.ext_iff]
    split_ifs <;> rfl
  · have hi : k ≠ i.val := fun h => hk (h ▸ i.2)
    have hj : k ≠ j.val := fun h => hk (h ▸ j.2)
    simp [mixedSlots, hk, hi, hj]

private theorem mixed_trace_zero {n l : ℕ} (hn : 0 < n) {T : SpinTensor n l}
    (hT : IsSymmetricTraceless T) (e : Sph n) {ι : Type*} [Fintype ι]
    (B : OrthonormalBasis ι ℝ (SpinTangent e)) (s : Finset (Fin l)) (u : SpinTangent e)
    (hsmall : ∀ r : Finset (Fin l), r ⊂ s → tensorForm T (mixedSlots e r u) = 0) :
    (∑ b, deriv (deriv (fun t : ℝ => tensorForm T (mixedSlots e s (u + t • B b)))) 0) = 0 := by
  classical
  let A := tangentForm T e s
  have hline (w : SpinTangent e) :
      (fun t : ℝ => tensorForm T (mixedSlots e s (u + t • w))) =
        fun t => A (fun _ => u + t • w) := by
    exact funext fun t => mixed_eq_tangentForm T e s (u + t • w)
  simp_rw [hline]
  have hder (w : SpinTangent e) (t : ℝ) : HasDerivAt (fun z : ℝ => u + z • w) w t := by
    simpa using ((hasDerivAt_id t).smul_const w).const_add u
  simp_rw [deriv_deriv_diagonal A (f' := fun _ => _) (Eventually.of_forall (hder _))
    (hasDerivAt_const _ _), zero_smul, add_zero]
  rw [sum_comm]
  apply sum_eq_zero
  intro i _
  rw [sum_comm]
  apply sum_eq_zero
  intro j _
  by_cases hij : j = i
  · subst j
    have haz : A (update (fun _ => u) i 0) = 0 := A.map_coord_zero i (by simp)
    simp [haz]
  · simp only [hij, ↓reduceIte, A, mixed_double_update]
    have hab : i.val ≠ j.val := fun h => hij (Subtype.ext h.symm)
    have ht := tensorForm_trace hn hT (poleBasis e B) (mixedSlots e s u) hab
    rw [Fintype.sum_option] at ht
    simp only [poleBasis_none, poleBasis_some] at ht
    have hupdate : update (update (mixedSlots e s u) i.val (e : Amb n)) j.val e =
        mixedSlots e ((s.erase i.val).erase j.val) u := by
      funext k
      simp only [mixedSlots, mem_erase, update_apply]
      split_ifs <;> simp_all
    have hc : (s.erase i.val).erase j.val ⊂ s :=
      (erase_subset _ _).trans_ssubset (erase_ssubset i.2)
    simpa only [hupdate, hsmall _ hc, zero_add] using ht

private theorem mixed_vanish {n l : ℕ} (hn : 2 ≤ n) {T : SpinTensor n l}
    (hT : IsSymmetricTraceless T) (e : Sph n)
    (hfix : ∀ g : Amb n ≃ₗᵢ[ℝ] Amb n, g e = (e : Amb n) → tensorRot g T = T)
    (he : tensorForm T (fun _ => (e : Amb n)) = 0) :
    ∀ (s : Finset (Fin l)) (x : SpinTangent e), tensorForm T (mixedSlots e s x) = 0 := by
  classical
  let d := Module.finrank ℝ (SpinTangent e)
  have hd : 0 < d := by have := tangent_finrank e; omega
  let B := stdOrthonormalBasis ℝ (SpinTangent e)
  let j : Fin d := ⟨0, hd⟩
  let u := B j
  have hu : ‖u‖ = 1 := B.orthonormal.norm_eq_one j
  suffices hs : ∀ s : Finset (Fin l), tensorForm T (mixedSlots e s u) = 0 by
    intro s x
    rw [mixed_radial e hfix s u hu x, hs s, zero_mul]
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    obtain hs | hs := s.eq_empty_or_nonempty
    · rw [hs, show mixedSlots e ∅ u = fun _ => (e : Amb n) by
        funext i
        simp [mixedSlots]]
      exact he
    have hsmall (r : Finset (Fin l)) (hr : r ⊂ s) :
        tensorForm T (mixedSlots e r u) = 0 := ih r hr
    rcases Nat.even_or_odd s.card with hpar | hpar
    · obtain ⟨k, hk⟩ := hpar
      have hkpos : 0 < k := by have := hs.card_pos; omega
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hkpos.ne'
      have htrace := mixed_trace_zero (by omega) hT e B s u hsmall
      let a := tensorForm T (mixedSlots e s u)
      have hsecond (w : SpinTangent e) :
          deriv (deriv (fun t : ℝ => tensorForm T (mixedSlots e s (u + t • w)))) 0 =
            a * ((m + 1 : ℝ) * (2 * ‖w‖ ^ 2 + (m : ℝ) * (2 * ⟪u, w⟫) ^ 2)) := by
        have hfun : (fun t : ℝ => tensorForm T (mixedSlots e s (u + t • w))) =
            fun t => a * ‖u + t • w‖ ^ (2 * (m + 1)) := by
          funext t
          rw [mixed_radial e hfix s u hu (u + t • w), show s.card = 2 * (m + 1) by omega]
        rw [hfun, deriv_const_mul_field', deriv_const_mul_field, radial_second u w hu]
      simp_rw [hsecond, ← mul_sum] at htrace
      refine (mul_eq_zero.mp htrace).resolve_right ?_
      apply ne_of_gt
      refine mul_pos (by positivity) ?_
      apply sum_pos
      · intro i _
        rw [B.orthonormal.norm_eq_one i]
        positivity
      · exact ⟨j, mem_univ _⟩
    · let g := (ℝ ∙ (e : Amb n)).reflection
      have hge : g e = (e : Amb n) :=
        Submodule.reflection_mem_subspace_eq_self (Submodule.mem_span_singleton_self _)
      have hgu : g (u : Amb n) = -(u : Amb n) := by
        have hh := Submodule.reflection_orthogonal_apply (ℝ ∙ (e : Amb n)) (u : Amb n)
        rw [Submodule.reflection_mem_subspace_eq_self u.2] at hh
        simpa [g] using (congrArg Neg.neg hh).symm
      have hm : g ∘ mixedSlots e s u = mixedSlots e s (-u) := by
        funext i
        by_cases hi : i ∈ s <;> simp [mixedSlots, hi, hge, hgu]
      have hinv := tensorForm_invariant e hfix g hge (mixedSlots e s u)
      rw [hm, mixed_eq_tangentForm, mixed_eq_tangentForm] at hinv
      have hp := (tangentForm T e s).map_smul_univ (fun _ => (-1 : ℝ)) (fun _ => u)
      simp only [neg_one_smul, prod_const, card_univ, Fintype.card_coe, smul_eq_mul,
        hpar.neg_one_pow, neg_one_mul] at hp
      rw [hp] at hinv
      rw [mixed_eq_tangentForm]
      linarith

private theorem stabilizer_eq_zero {n l : ℕ} (hn : 2 ≤ n) {T : SpinTensor n l}
    (hT : IsSymmetricTraceless T) (e : Sph n)
    (hfix : ∀ g : Amb n ≃ₗᵢ[ℝ] Amb n, g e = (e : Amb n) → tensorRot g T = T)
    (he : tensorForm T (fun _ => (e : Amb n)) = 0) : T = 0 := by
  classical
  apply tensorForm_diag_ext hT
  intro x
  let a := ⟪(e : Amb n), x⟫
  have hz : x - a • (e : Amb n) ∈ SpinTangent e := by
    simp [Submodule.mem_orthogonal_singleton_iff_inner_right, real_inner_smul_right,
      inner_sub_right, a, norm_eq_of_mem_sphere]
  let z : SpinTangent e := ⟨_, hz⟩
  have hx : (z : Amb n) + a • (e : Amb n) = x := sub_add_cancel x _
  have hsum := (tensorForm T).toMultilinearMap.map_add_univ
    (fun _ => (z : Amb n)) (fun _ => a • (e : Amb n))
  change tensorForm T (fun _ => (z : Amb n) + a • (e : Amb n)) =
    ∑ s : Finset (Fin l), tensorForm T (s.piecewise (fun _ => (z : Amb n))
      (fun _ => a • (e : Amb n))) at hsum
  rw [show (fun _ : Fin l => (z : Amb n) + a • (e : Amb n)) = (fun _ => x) by rw [hx]] at hsum
  rw [hsum]
  apply sum_eq_zero
  intro s _
  have hs : s.piecewise (fun _ => (z : Amb n)) (fun _ => a • (e : Amb n)) =
      fun i => (if i ∈ s then 1 else a) • mixedSlots e s z i := by
    funext i
    by_cases hi : i ∈ s <;> simp [mixedSlots, hi]
  rw [hs, (tensorForm T).map_smul_univ, mixed_vanish hn hT e hfix he s z, smul_zero]

private theorem zonal_line {n l : ℕ} (hn : 2 ≤ n)
    {P : SpinTensor n l →L[ℝ] SpinTensor n l} {c : ℝ} (h : IsSpinHarmonic P c)
    (e : Sph n) (T : SpinTensor n l) (hT : IsSymmetricTraceless T)
    (hfix : ∀ g : Amb n ≃ₗᵢ[ℝ] Amb n, g e = (e : Amb n) → tensorRot g T = T) :
    T = inner ℝ (spinHarmonic P c e) T • spinHarmonic P c e := by
  let H := spinHarmonic P c e
  let a := inner ℝ H T
  let R := T - a • H
  have hH : IsSymmetricTraceless H := by
    refine ⟨fun σ i => ?_, fun hl i => ?_⟩
    · simp [H, spinHarmonic, (h.2.1 _).1.1 σ i]
    · simp only [H, spinHarmonic, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ← mul_sum]
      rw [(h.2.1 _).1.2 hl i, mul_zero]
  have hR : IsSymmetricTraceless R := by
    refine ⟨fun σ i => ?_, fun hl i => ?_⟩
    · simp [R, hT.1 σ i, hH.1 σ i]
    · simp only [R, WithLp.ofLp_sub, Pi.sub_apply, WithLp.ofLp_smul, Pi.smul_apply,
        smul_eq_mul, sum_sub_distrib, ← mul_sum]
      rw [hT.2 hl i, hH.2 hl i, mul_zero, sub_zero]
  have hrot (g : Amb n ≃ₗᵢ[ℝ] Amb n) (hg : g e = (e : Amb n)) : tensorRot g R = R := by
    have hgT := hfix g hg
    have hgH := harmonic_fixed (by omega) h e g hg
    have rot (X : SpinTensor n l) (i : Fin l → Fin n) :
        tensorRot g X i =
          ∑ j, X j * ∏ k, g (EuclideanSpace.single (j k) 1) (i k) := rfl
    have hsub : tensorRot g (T - a • H) = tensorRot g T - a • tensorRot g H := by
      ext i
      simp only [rot, WithLp.ofLp_sub, Pi.sub_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
        sub_mul, sum_sub_distrib, mul_assoc, ← mul_sum]
    change tensorRot g (T - a • H) = T - a • H
    rw [hsub, hgT, show tensorRot g H = H from hgH]
  have hunit : inner ℝ H H = 1 := inner_self_eq_one_of_norm_eq_one (h.2.2 e)
  have horth : inner ℝ H R = 0 := by
    change inner ℝ H (T - a • H) = 0
    rw [inner_sub_right, real_inner_smul_right, hunit, mul_one, sub_self]
  have hre : tensorForm R (fun _ => (e : Amb n)) = 0 := by
    have hp := (h.2.1 (spinPower l (e : Amb n))).2 R hR
    rw [inner_sub_left, sub_eq_zero] at hp
    rw [tensorForm_diag, hp]
    refine (mul_eq_zero.mp ?_).resolve_left (ne_of_gt h.1)
    simpa [H, spinHarmonic, real_inner_smul_left] using horth
  exact sub_eq_zero.mp (stabilizer_eq_zero hn hR e hrot hre)

theorem HarmonicZonal.proof : HarmonicZonal.Stmt := by
  intro n l hn P c h e T hT hfix
  exact zonal_line hn h e T hT hfix

end

end SigmaModel.Bg
