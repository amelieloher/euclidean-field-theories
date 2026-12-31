module

public import SigmaModel.Proofs.Point.WaveLayer.FirstOrder
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Shift

/-! Duhamel comparison with a uniformly bounded source in a closed wave graph, L7436–L7439. -/

public section

open scoped InnerProductSpace
namespace SigmaModel.WaveLayer

open Bg FormCalc

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {G : Submodule ℂ (WithLp 2 (E × F))}
    {W : ℝ → WithLp 2 (E × F) →L[ℂ] WithLp 2 (E × F)}

local notation "V" => WithLp 2 (E × F)
local notation "pair" => WithLp.toLp 2

private theorem compare_pairing (hG : Spectrum.IsClosedGraph G) (hW : IsWaveGroup G W)
    {z dz : ℝ → V} (hz : ∀ s, HasDerivAt z (Complex.I • dz s) s)
    (t M : ℝ)
    (herr : ∀ s ∈ Set.uIcc 0 t, ∃ h : V, pair ((z s).fst,h.snd) ∈ G ∧
      GraphAdjoint G (z s).snd h.fst ∧ ‖dz s-h‖ ≤ M)
    (p q : V) (hpd : pair (p.fst,q.snd) ∈ G) (hpa : GraphAdjoint G p.snd q.fst) :
    ‖⟪p,z t-W t (z 0)⟫_ℂ‖ ≤ |t| * M * ‖p‖ := by
  let φ (s : ℝ) := ⟪W (s-t) p,z s⟫_ℂ
  have hφ (s : ℝ) : HasDerivAt φ
      (Complex.I * (⟪W (s-t) p,dz s⟫_ℂ - ⟪W (s-t) q,z s⟫_ℂ)) s := by
    have hh : HasDerivAt (fun r => W r p) (Complex.I • W (s-t) q) (s-t) :=
      hW.deriv _ _ _ _ hpd hpa (s-t)
    have h := HasDerivAt.comp_sub_const s t hh
    have he := h.inner ℂ (hz s)
    change HasDerivAt φ
      (⟪W (s-t) p,Complex.I • dz s⟫_ℂ +
        ⟪Complex.I • W (s-t) q,z s⟫_ℂ) s at he
    rw [inner_smul_right, inner_smul_left, Complex.conj_I, neg_mul, ← sub_eq_add_neg,
      ← mul_sub] at he
    exact he
  have hnorm (s : ℝ) (hs : s ∈ Set.uIcc 0 t) : ‖deriv φ s‖ ≤ M * ‖p‖ := by
    obtain ⟨a,ha,haa,hab⟩ := herr s hs
    have hp := wave_preserves hG hW hpd hpa (s-t)
    have h₁ := hp.2 _ ha
    have h₂ := haa _ hp.1
    have hs' : ⟪W (s-t) q,z s⟫_ℂ = ⟪W (s-t) p,a⟫_ℂ := by
      rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]
      change ⟪(W (s-t) q).fst,(z s).fst⟫_ℂ =
        ⟪(W (s-t) p).snd,a.snd⟫_ℂ at h₁
      change ⟪a.fst,(W (s-t) p).fst⟫_ℂ =
        ⟪(z s).snd,(W (s-t) q).snd⟫_ℂ at h₂
      change ⟪(W (s-t) q).fst,(z s).fst⟫_ℂ + ⟪(W (s-t) q).snd,(z s).snd⟫_ℂ =
        ⟪(W (s-t) p).fst,a.fst⟫_ℂ + ⟪(W (s-t) p).snd,a.snd⟫_ℂ
      rw [h₁, show ⟪(W (s-t) q).snd,(z s).snd⟫_ℂ =
          ⟪(W (s-t) p).fst,a.fst⟫_ℂ from by
        calc
          _ = star ⟪(z s).snd,(W (s-t) q).snd⟫_ℂ := (inner_conj_symm _ _).symm
          _ = star ⟪a.fst,(W (s-t) p).fst⟫_ℂ := congrArg star h₂.symm
          _ = _ := inner_conj_symm _ _, add_comm]
    rw [(hφ s).deriv, hs', ← inner_sub_right, norm_mul, Complex.norm_I, one_mul]
    exact (norm_inner_le_norm _ _).trans (by
      rw [wave_norm hW, mul_comm M]
      gcongr)
  have hmv := (convex_uIcc (0 : ℝ) t).norm_image_sub_le_of_norm_deriv_le
    (fun s _ => (hφ s).differentiableAt) hnorm
    Set.left_mem_uIcc Set.right_mem_uIcc
  have heq : φ t - φ 0 = ⟪p,z t-W t (z 0)⟫_ℂ := by
    change ⟪W (t-t) p,z t⟫_ℂ - ⟪W (0-t) p,z 0⟫_ℂ = _
    rw [sub_self, hW.zero, one_apply_eq_self, zero_sub, wave_inner hW,
      inner_sub_right]
  rw [heq, Real.norm_eq_abs, sub_zero] at hmv
  exact hmv.trans_eq (by ring)

/-- If a differentiable curve solves the first-order equation up to a bounded error,
its distance from the exact unitary orbit is bounded by elapsed time times that error. -/
theorem wave_compare (hG : Spectrum.IsClosedGraph G) (hW : IsWaveGroup G W)
    {z dz : ℝ → V} (hz : ∀ s, HasDerivAt z (Complex.I • dz s) s)
    (t M : ℝ)
    (herr : ∀ s ∈ Set.uIcc 0 t, ∃ h : V, pair ((z s).fst,h.snd) ∈ G ∧
      GraphAdjoint G (z s).snd h.fst ∧ ‖dz s-h‖ ≤ M) :
    ‖W t (z 0)-z t‖ ≤ |t| * M := by
  obtain ⟨K,hK,hblock,_⟩ := SpectrumWaveGraph.proof E F G hG
  let v := z t-W t (z 0)
  have hclosed : IsClosed {p : V | ‖⟪p,v⟫_ℂ‖ ≤ |t| * M * ‖p‖} :=
    isClosed_le (by fun_prop) (by fun_prop)
  have hp : ∀ p : V, ‖⟪p,v⟫_ℂ‖ ≤ |t| * M * ‖p‖ := by
    intro p
    refine closure_minimal ?_ hclosed (hK.dense_domain p)
    rintro a ⟨b,hb⟩
    obtain ⟨hd,ha⟩ := (hblock a.fst b.fst a.snd b.snd).mp hb
    exact compare_pairing hG hW hz t M herr a b hd ha
  have h := hp v
  change ‖⟪v,v⟫_ℂ‖ ≤ _ at h
  rw [inner_self_eq_norm_sq_to_K, norm_pow] at h
  rw [RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)] at h
  rw [norm_sub_rev]
  change ‖v‖ ≤ _
  by_cases hv : v = 0
  · rw [hv,norm_zero]
    have hM := (herr 0 Set.left_mem_uIcc).choose_spec.2.2
    exact mul_nonneg (abs_nonneg _) ((norm_nonneg _).trans hM)
  · exact le_of_mul_le_mul_right (by simpa only [pow_two] using h) (norm_pos_iff.mpr hv)

omit [CompleteSpace E] [CompleteSpace F] [InnerProductSpace ℂ E] [InnerProductSpace ℂ F] in
/-- Changing just the second coordinate of a Hilbert pair costs that coordinate's norm. -/
theorem norm_pair_change (k : E) (d e : F) :
    ‖pair (k,d)-pair (k,d+e)‖ = ‖e‖ := by
  rw [← WithLp.toLp_sub, Prod.mk_sub_mk, sub_self, show d-(d+e) = -e by abel]
  simp

end SigmaModel.WaveLayer

