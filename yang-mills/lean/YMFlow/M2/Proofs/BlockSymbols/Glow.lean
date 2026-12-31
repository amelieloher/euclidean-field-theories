module

public import YMFlow.M2.Proofs.BlockSymbols.Block0
import YMFlow.Lib.Torus.PJ2

/-!
# x.blocksymbols: the lower bound of `𝒦̃̂ ⊕ 1` off the range of `∇̃̂ ⊕ 0` (11:385-387)

For `w ⊥ range(∇̃̂ ⊕ 0)` write `𝒜̂⁻¹w = (a, χ, B)`, `B = B₁ + ĥφ` with `ĥᴴB₁ = 0`. The second identity puts
`𝒜̂(0, χ, ĥφ)` in the range of `∇̃̂ ⊕ 0`, so `|w - u|² ≤ |𝒜̂(a,0,B₁) - u|²` for every `u ⊥ range(∇̃̂ ⊕ 0)`, and
(e.blockform) gives `qf(𝒦̃̂ ⊕ 1)(w) = qf 𝒞̂⁻¹(a) + b⁻² qf 𝒦̂(B₁) ≥ c₀|a|² + c₀b⁻²|h|²|B₁|²`. With `u = 0` this is
the bound for `k ≠ 0`; at `k = 0` (`ĥ = 0`) with `u = 𝒜̂(0,0,B) ∈ 𝔳` it is the gap of 11:387.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.BlockSymbols

open YMFlow YMFlow.M2 Matrix
open scoped Matrix ComplexOrder

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

/-- A continuous function which is constant on `(0,1)` has that value at `0`. -/
theorem lim_const {V : Type} [TopologicalSpace V] [T2Space V] {f : ℝ → V} (hf : Continuous f) {v : V}
    (h : ∀ s ∈ Set.Ioo (0 : ℝ) 1, f s = v) : f 0 = v := by
  have h1 := (hf.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have h2 : f =ᶠ[nhdsWithin 0 (Set.Ioi 0)] fun _ => v := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with s hs
    exact h s hs
  exact tendsto_nhds_unique (h1.congr' h2) tendsto_const_nhds

theorem continuous_rs {ι ι' : Type} [Fintype ι] [Fintype ι'] {adE : Matrix ι ι ℝ} {adE' : Matrix ι' ι' ℝ}
    (hC : Covariant.Stmt) {O : TKernel ι ι'} {Oz : Pt ℤ → Fin 3 → Matrix ι ι' ℝ}
    (hO : O.IsCovariantWith adE adE' Oz) (i : ι) (j : ι') : Continuous fun k => rs O k i j := by
  rw [← sym0_eq hO]
  exact (((hC.1.2 _ _ _ _ _ _ hO).2 0).1 i j 0).continuous

theorem continuous_mulVec_kj {ι ι' : Type} [Fintype ι'] {F : (Dir → ℝ) → Matrix ι ι' ℂ}
    (hF : ∀ i j, Continuous fun k => F k i j) (j : Dir) (v : ι' → ℂ) :
    Continuous fun s => F (kj j s) *ᵥ v := by
  refine continuous_pi fun i => ?_
  simp only [Matrix.mulVec, dotProduct]
  exact continuous_finsetSum _ fun l _ => ((hF i l).comp (continuous_kj j)).mul continuous_const

/-- The coarse basis vector `e_j ⊗ u_β`. -/
def eJ (j : Dir) (β : LieIdx N) : CellIdx 1 N → ℂ := fun c' => if c'.2.1 = j ∧ c'.2.2 = β then 1 else 0

theorem hcol_kj_mulVec (j : Dir) (s : ℝ) (β : LieIdx N) :
    YMFlow.Lib.Taylor.hcol (kj j s) *ᵥ phiB β = (Complex.exp ((s : ℂ) * Complex.I) - 1) • eJ j β := by
  ext c'
  rw [hcol_mulVec, Pi.smul_apply, smul_eq_mul, eJ]
  simp only [kj]
  by_cases h1 : c'.2.1 = j <;> by_cases h2 : c'.2.2 = β <;> simp [h1, h2]

section

variable {K : Construction N ε} {W0 : LocalAction N c Cj} {X : Lie N} {c₀ : ℝ}

/-- **`𝒦̂(0) = 0`**: `𝒦̂ĥ = 0` along `k = se_j`, and continuity. -/
theorem rs_Kc_zero (d : Data1 K W0 X c₀) : rs (Kcoarse W0 X) 0 = 0 := by
  obtain ⟨Kz, hK⟩ := d.Kc
  have hcol0 : ∀ j β, rs (Kcoarse W0 X) 0 *ᵥ eJ j β = 0 := by
    intro j β
    have h := lim_const (continuous_mulVec_kj (continuous_rs d.d0.hC hK) j (eJ j β))
      (v := 0) (fun s hs => ?_)
    · simpa [kj] using h
    · have e := congrArg (fun M => M *ᵥ phiB β) (rs_Kc_hcol d (kj j s))
      simp only [Matrix.zero_mulVec, ← Matrix.mulVec_mulVec, hcol_kj_mulVec, Matrix.mulVec_smul] at e
      exact (smul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr (exp_ne_one hs))
  ext c₁ c'
  have e := congrFun (hcol0 c'.2.1 c'.2.2) c₁
  simp only [Matrix.mulVec, dotProduct, eJ, mul_ite, mul_one, mul_zero, Pi.zero_apply] at e
  rw [Finset.sum_eq_single c'] at e
  · simpa using e
  · intro c₂ _ hc; rw [if_neg]; rintro ⟨h1, h2⟩; exact hc (cell1_ext h1 h2)
  · simp

end

theorem qf_blocks {ι κ : Type} [Fintype ι] [Fintype κ] (P : Matrix ι ι ℂ) (Q : Matrix κ κ ℂ) (v : ι ⊕ κ → ℂ) :
    qf (Matrix.fromBlocks P 0 0 Q) v = qf P (fun i => v (Sum.inl i)) + qf Q (fun j => v (Sum.inr j)) := by
  rw [qf, ← Sum.elim_comp_inl_inr v, Matrix.fromBlocks_mulVec]
  simp [qf, dotProduct, Fintype.sum_sum_type, Function.comp_def]

theorem qf_conj {ι κ : Type} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℂ) (G : Matrix ι ι ℂ) (x : κ → ℂ) :
    qf (Aᴴ * (G * A)) x = qf G (A *ᵥ x) := by
  rw [qf, qf, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dot_mulVec_adj, conjTranspose_conjTranspose]

theorem qf_smul_left {ι : Type} [Fintype ι] (r : ℝ) (M : Matrix ι ι ℂ) (v : ι → ℂ) :
    qf (r • M) v = r * qf M v := by
  simp [qf, Matrix.smul_mulVec, dotProduct_smul, Complex.real_smul]

section

variable {K : Construction N ε} {W0 : LocalAction N c Cj} {X : Lie N} {c₀ : ℝ}

theorem rs_A_inv (d : Data1 K W0 X c₀) : ∃ Ainv : TKernel (FreeIdx K.b N ⊕ (IntIdx K.b N ⊕ CellIdx 1 N))
    (CellIdx K.b N ⊕ CellIdx 1 N), ∀ k, rs (changeA K W0 X) k * rs Ainv k = 1 := by
  obtain ⟨Az, hA⟩ := d.d0.covA
  obtain ⟨Ainv, ⟨Aiz, hAi⟩, hAAi, -⟩ := d.d0.invA
  refine ⟨Ainv, fun k => ?_⟩
  have m := (rs_mul d.d0.hC (anti_pair X K.b) (YMFlow.Lib.SUChart.anti_triple X K.b) (anti_pair X K.b) hA hAi).2 k
  rwa [hAAi, rs_one, eq_comm] at m

/-- **The core of 11:385-387**: `w ⊥ range(∇̃̂ ⊕ 0)` is `𝒜̂(a,0,B₁)` plus a vector of that range, with
`ĥᴴB₁ = 0`, and `qf(𝒦̃̂ ⊕ 1)(w) ≥ c₀|a|² + c₀b⁻²|h|²|B₁|²`. -/
theorem glow_core (d : Data1 K W0 X c₀) (hb : 0 < K.b) (k : Dir → ℝ) (w : CellIdx K.b N ⊕ CellIdx 1 N → ℂ) :
    ∃ (a : FreeIdx K.b N → ℂ) (B₁ : CellIdx 1 N → ℂ) (z : FunIdx K.b N → ℂ),
      (YMFlow.Lib.Taylor.hcol k)ᴴ *ᵥ B₁ = 0 ∧
      w = rs (changeA K W0 X) k *ᵥ Sum.elim a (Sum.elim 0 B₁) +
        Matrix.fromRows (rs (gradTilde K.b X) k) (0 : Matrix (CellIdx 1 N) (FunIdx K.b N) ℂ) *ᵥ z ∧
      c₀ * nsq a + c₀ * hSq k / (K.b : ℝ) ^ 2 * nsq B₁ ≤
        qf (Matrix.fromBlocks (rs (Ktilde K.b W0 X) k) 0 0 1) w := by
  obtain ⟨Ainv, hAi⟩ := rs_A_inv d
  set A := rs (changeA K W0 X) k
  set x := rs Ainv k *ᵥ w
  set a : FreeIdx K.b N → ℂ := fun i => x (Sum.inl i)
  set χ : IntIdx K.b N → ℂ := fun i => x (Sum.inr (Sum.inl i))
  set Bv : CellIdx 1 N → ℂ := fun i => x (Sum.inr (Sum.inr i))
  obtain ⟨φ, hφ⟩ := normal_eq (YMFlow.Lib.Taylor.hcol k) Bv
  set B₁ := Bv - YMFlow.Lib.Taylor.hcol k *ᵥ φ
  have hb' : (K.b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  set Y := Matrix.fromRows (0 : Matrix (FreeIdx K.b N) (IntIdx K.b N ⊕ FunIdx 1 N) ℂ)
    (Matrix.fromRows (Matrix.fromCols (1 : Matrix (IntIdx K.b N) (IntIdx K.b N) ℂ) 0)
      (Matrix.fromCols (0 : Matrix (CellIdx 1 N) (IntIdx K.b N) ℂ)
        ((((K.b : ℝ)⁻¹ : ℝ) : ℂ) • YMFlow.Lib.Taylor.hcol k)))
  set v' : IntIdx K.b N ⊕ FunIdx 1 N → ℂ := Sum.elim χ ((K.b : ℂ) • φ)
  have hx : x = Sum.elim a (Sum.elim 0 B₁) + Y *ᵥ v' := by
    ext t
    rcases t with t | t | t
    · simp [Y, a, Matrix.fromRows_mulVec]
    · simp [Y, χ, v', Matrix.fromRows_mulVec, Matrix.fromBlocks_mulVec]
    · simp only [Y, v', B₁, Bv, Matrix.fromRows_mulVec, Matrix.fromCols_mulVec, Sum.elim_inr, Pi.add_apply,
        Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.zero_mulVec, zero_add, Matrix.smul_mulVec,
        Matrix.mulVec_smul, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      push_cast
      field_simp
      ring
  have hw : w = A *ᵥ x := by
    rw [Matrix.mulVec_mulVec, hAi, Matrix.one_mulVec]
  refine ⟨a, B₁, rs (changeB K.b X) k *ᵥ v', hφ, ?_, ?_⟩
  · rw [hw, hx, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, sym_second d.d0 k]
  · have hq : qf (Matrix.fromBlocks (rs (Ktilde K.b W0 X) k) 0 0 1) w =
        qf (rs (CinvOp K W0 X) k) a + ((K.b : ℝ) ^ 2)⁻¹ * qf (rs (Kcoarse W0 X) k) Bv := by
      rw [hw, ← qf_conj, rs_block d, qf_blocks, qf_blocks, qf_smul_left]
      simp [qf, a, Bv]
    have hK : qf (rs (Kcoarse W0 X) k) Bv = qf (rs (Kcoarse W0 X) k) B₁ := by
      rw [show Bv = B₁ + YMFlow.Lib.Taylor.hcol k *ᵥ φ by simp [B₁]]
      exact qf_add_ker (rs_Kc_herm d k) _ _ (by rw [Matrix.mulVec_mulVec, rs_Kc_hcol d, Matrix.zero_mulVec])
    rw [hq, hK]
    have h1 := qf_Ci_low d k a
    have h2 := qf_Kc_low d k B₁ hφ
    have hb2 : (0 : ℝ) < (K.b : ℝ) ^ 2 := by positivity
    have e : c₀ * hSq k / (K.b : ℝ) ^ 2 * nsq B₁ = ((K.b : ℝ) ^ 2)⁻¹ * (c₀ * hSq k * nsq B₁) := by
      field_simp
    rw [e]
    have := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hb2.le)
    linarith

theorem nsq_elim3 {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν] (a : ι → ℂ) (B : ν → ℂ) :
    nsq (Sum.elim a (Sum.elim (0 : κ → ℂ) B)) = nsq a + nsq B := by
  simp [nsq_eq, Fintype.sum_sum_type]

end

/-- `|M v|² ≤ (Σ m²)|v|²` for entries `|M_ij| ≤ m_ij` (Cauchy-Schwarz row by row). -/
theorem nsq_mulVec_le {ι κ : Type} [Fintype ι] [Fintype κ] (M : Matrix ι κ ℂ) (m : ι → κ → ℝ)
    (hm : ∀ i j, ‖M i j‖ ≤ m i j) (v : κ → ℂ) : nsq (M *ᵥ v) ≤ (∑ i, ∑ j, m i j ^ 2) * nsq v := by
  rw [nsq_eq, nsq_eq, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 : ‖(M *ᵥ v) i‖ ≤ ∑ j, m i j * ‖v j‖ := by
    simp only [Matrix.mulVec, dotProduct]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hm i j) (norm_nonneg _)
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (m i) (fun j => ‖v j‖)
  rw [Complex.normSq_eq_norm_sq]
  calc ‖(M *ᵥ v) i‖ ^ 2 ≤ (∑ j, m i j * ‖v j‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ _ := h2
    _ = (∑ j, m i j ^ 2) * ∑ j, Complex.normSq (v j) := by simp [Complex.normSq_eq_norm_sq]

/-- The order-0 symbol of a covariant kernel is bounded uniformly in `k`. -/
theorem rs_bound {ι ι' : Type} [Fintype ι] [Fintype ι'] {adE : Matrix ι ι ℝ} {adE' : Matrix ι' ι' ℝ}
    (hC : Covariant.Stmt) {O : TKernel ι ι'} {Oz : Pt ℤ → Fin 3 → Matrix ι ι' ℝ}
    (hO : O.IsCovariantWith adE adE' Oz) : ∃ α : ℝ, 0 < α ∧ ∀ k v, nsq (rs O k *ᵥ v) ≤ α * nsq v := by
  have hn : ∀ k z i j, ‖((O 0 0 z i j : ℝ) : ℂ) * ewave k z‖ = |O 0 0 z i j| := by
    intro k z i j
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, ewave, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hs : ∀ k i j, Summable fun z => ‖((O 0 0 z i j : ℝ) : ℂ) * ewave k z‖ := by
    intro k i j
    have s := ((hC.2.2.2.2.2.2.2.2.2.1 ι ι' adE adE' O Oz hO 0 i j).1 k).1
    simp only [coeff0 hO] at s
    exact s
  refine ⟨1 + ∑ i, ∑ j, (∑' z, |O 0 0 z i j|) ^ 2, by positivity, fun k v => ?_⟩
  refine (nsq_mulVec_le _ (fun i j => ∑' z, |O 0 0 z i j|) (fun i j => ?_) v).trans ?_
  · rw [rs]
    refine (norm_tsum_le_tsum_norm (hs k i j)).trans (le_of_eq ?_)
    exact tsum_congr fun z => hn k z i j
  · have := nsq_nonneg v
    nlinarith

section

variable {K : Construction N ε} {W0 : LocalAction N c Cj} {X : Lie N} {c₀ : ℝ}

end

end YMFlow.M2.Proofs.BlockSymbols
