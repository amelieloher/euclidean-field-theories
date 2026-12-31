module

public import YMFlow.M2.Proofs.Output.GInvT
public import YMFlow.M2.Proofs.Output.Proj
public import YMFlow.M2.Proofs.Output.Perm
import YMFlow.Lib.Taylor.Taylor04
import YMFlow.Lib.Taylor.Taylor11
import YMFlow.Lib.Taylor.Taylor19
import YMFlow.Lib.Taylor.Taylor23

/-!
# l.output (ii): from the tori to `ℤ⁴` (Step 4)

For finitely supported `A`, `φ` and `S = gaugeSupp A φ`, the function of (e.invariant) is
`Σ_{d ≤ n} (1/d!) Σ_{e ∈ S^d} Σ_α m(d,e,α) q_{e,α}(z)`, with the coefficients `m(d,e,α) = G'_{h,d}(e)[u_α]` and
functions `q_{e,α}` which do not depend on the forms (`target_eq`); its Taylor coefficient is linear in the
finitely many numbers `m` (`taylorCoeff_Phi`). On a torus of side `L_c` larger than the support, the torus function of
`torus_gaugeInv` at the projections of `A` and `φ` is the same expression with the torus coefficients (`torus_eq`),
which converge to those of `ℤ⁴` (`Hyps.tendsto`). Hence the coefficients of order `≤ n` vanish on `ℤ⁴`. The vanishing
on gradients of `G'_{h,2}` is the observation of x.gaugeobs with the zero family.
-/

public section

noncomputable section

namespace YMFlow.M2.Proofs.Output

open Filter Topology Finset

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

/-- The basis monomial along the gauge curve minus that along the line. -/
@[expose] def qd (A : Link ℤ →₀ Lie N) (φ : Pt ℤ →₀ Lie N) {d : ℕ} (es : Fin d → Link ℤ)
    (α : Fin d → LieIdx N) (t : ℝ) : ℝ :=
  ∏ i, inner ℝ (lieBasis N (α i)) (gaugeLie (t • ⇑A) (t • ⇑φ) (es i)) -
    ∏ i, inner ℝ (lieBasis N (α i)) ((t • ⇑A) (es i))

theorem contDiffAt_qd (hN : 0 < N) (A : Link ℤ →₀ Lie N) (φ : Pt ℤ →₀ Lie N) {d : ℕ}
    (es : Fin d → Link ℤ) (α : Fin d → LieIdx N) (n : ℕ) : ContDiffAt ℝ n (qd A φ es α) 0 := by
  unfold qd
  refine (contDiffAt_prod fun i _ => ?_).sub (contDiffAt_prod fun i _ => ?_)
  · have : ContDiffAt ℝ n (fun t : ℝ => gaugeLie (t • ⇑A) (t • ⇑φ) (es i)) 0 := by
      simp only [Lib.Taylor.gaugeLie_smul_apply]
      exact (curveF hN _ _ _).1.of_le (by exact_mod_cast le_top)
    exact contDiffAt_const.inner ℝ this
  · have : ContDiffAt ℝ n (fun t : ℝ => (t • ⇑A) (es i)) 0 := by
      simp only [Pi.smul_apply]
      exact (contDiff_id.smul contDiff_const).contDiffAt
    exact contDiffAt_const.inner ℝ this

/-- The expression with coefficients `m`. -/
@[expose] def PhiM (A : Link ℤ →₀ Lie N) (φ : Pt ℤ →₀ Lie N) (n : ℕ)
    (m : (d : ℕ) → (Fin d → Link ℤ) → (Fin d → LieIdx N) → ℝ) (t : ℝ) : ℝ :=
  ∑ d ∈ Icc 1 n, ((d.factorial : ℝ))⁻¹ * ∑ es ∈ Fintype.piFinset (fun _ : Fin d => gaugeSupp A φ),
    ∑ α : Fin d → LieIdx N, m d es α * qd A φ es α t

/-- Its Taylor coefficient. -/
@[expose] def LinM (A : Link ℤ →₀ Lie N) (φ : Pt ℤ →₀ Lie N) (n u : ℕ)
    (m : (d : ℕ) → (Fin d → Link ℤ) → (Fin d → LieIdx N) → ℝ) : ℝ :=
  ∑ d ∈ Icc 1 n, ((d.factorial : ℝ))⁻¹ * ∑ es ∈ Fintype.piFinset (fun _ : Fin d => gaugeSupp A φ),
    ∑ α : Fin d → LieIdx N, m d es α * taylorCoeff u (qd A φ es α)

theorem taylorCoeff_Phi (hN : 0 < N) (A : Link ℤ →₀ Lie N) (φ : Pt ℤ →₀ Lie N) (n u : ℕ)
    (m : (d : ℕ) → (Fin d → Link ℤ) → (Fin d → LieIdx N) → ℝ) :
    taylorCoeff u (PhiM A φ n m) = LinM A φ n u m := by
  have hin : ∀ d, ContDiffAt ℝ u (fun t => ∑ es ∈ Fintype.piFinset (fun _ : Fin d => gaugeSupp A φ),
      ∑ α : Fin d → LieIdx N, m d es α * qd A φ es α t) 0 := fun d =>
    ContDiffAt.sum fun es _ => ContDiffAt.sum fun α _ => contDiffAt_const.mul (contDiffAt_qd hN A φ es α u)
  unfold PhiM LinM
  rw [Lib.Taylor.taylorCoeff_sum_Output _ _ u fun d _ => contDiffAt_const.mul (hin d)]
  refine Finset.sum_congr rfl fun d _ => ?_
  refine (Lib.Taylor.taylorCoeff_const_mul _ (fun t => ∑ es ∈ Fintype.piFinset (fun _ : Fin d => gaugeSupp A φ),
      ∑ α : Fin d → LieIdx N, m d es α * qd A φ es α t) u).trans ?_
  congr 1
  rw [Lib.Taylor.taylorCoeff_sum_Output _ _ u fun es _ => ContDiffAt.sum fun α _ =>
    contDiffAt_const.mul (contDiffAt_qd hN A φ es α u)]
  refine Finset.sum_congr rfl fun es _ => ?_
  rw [Lib.Taylor.taylorCoeff_sum_Output _ _ u fun α _ => contDiffAt_const.mul (contDiffAt_qd hN A φ es α u)]
  exact Finset.sum_congr rfl fun α _ => Lib.Taylor.taylorCoeff_const_mul _ _ u

/-- The function of (e.invariant) for forms of `ℤ⁴`. -/
theorem target_eq (A : Link ℤ →₀ Lie N) (φ : Pt ℤ →₀ Lie N) (n : ℕ) (F : (l : ℕ) → Form N l) :
    (fun z : ℝ => ∑ l ∈ Icc 1 n, ((l.factorial : ℝ))⁻¹ *
      ((F l).evalOn (gaugeSupp A φ) (gaugeLie (z • ⇑A) (z • ⇑φ)) -
        (F l).evalOn (gaugeSupp A φ) (z • ⇑A))) =
      PhiM A φ n (fun d es α => F d es (fun i => lieBasis N (α i))) := by
  funext z
  unfold PhiM
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [evalOn_expand, evalOn_expand, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun es _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [qd, mul_sub]

/-- The torus function at the projections, for a torus larger than the support. -/
theorem torus_eq (K : Construction N ε) (H : HaarChart N) {q : ℕ} (W : Fin (q + 1) → LocalAction N c Cj)
    (Lc : ℕ+) (A : Link ℤ →₀ Lie N) (φ : Pt ℤ →₀ Lie N)
    (hinj : Set.InjOn (proj Lc) (curvePts A φ : Set (Pt ℤ))) (h n : ℕ) :
    (fun t => ∑ d ∈ Icc 1 n, ((d.factorial : ℝ))⁻¹ *
      (QT K H W Lc h d (gcurve (projFieldZ Lc A) (projPt Lc φ) t) - QT K H W Lc h d (t • projFieldZ Lc A))) =
      PhiM A φ n (fun d es α => GprimeT K H q (W 0).kernel (actionForms W) Lc (K.fineSide Lc) h d
        (fun i => (projLink Lc (es i), α i))) := by
  have hinjL : Set.InjOn (projLink Lc) (gaugeSupp A φ : Set (Link ℤ)) :=
    projLink_injOn (hinj.mono (by intro x hx; simp only [curvePts, Finset.coe_union]; exact Or.inl hx))
  funext t
  unfold PhiM
  refine Finset.sum_congr rfl fun d _ => ?_
  congr 1
  simp only [QT]
  rw [polyK_proj _ (gaugeSupp A φ) hinjL _ (gaugeLie (t • ⇑A) (t • ⇑φ))
      (fun e he => gcurve_proj A φ hinj he t) (fun f hf => gcurve_proj_zero A φ hf t),
    polyK_proj _ (gaugeSupp A φ) hinjL _ (t • ⇑A)
      (fun e he => by
        simp only [Pi.smul_apply]
        rw [projFieldZ_projLink A hinjL (fun x hx => mem_gaugeSupp_left hx) he])
      (fun f hf => by
        simp only [Pi.smul_apply]
        rw [projFieldZ_eq_zero A fun e he hef => hf (Finset.mem_image.2 ⟨e, mem_gaugeSupp_left he, hef⟩),
          smul_zero]),
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun es _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [qd, mul_sub]

theorem sum_basis_prod {d : ℕ} (g : (Fin d → LieIdx N) → ℝ) (α : Fin d → LieIdx N) :
    ∑ β : Fin d → LieIdx N, g β * ∏ i, inner ℝ (lieBasis N (β i)) (lieBasis N (α i)) = g α := by
  rw [Finset.sum_eq_single α]
  · rw [Finset.prod_eq_one, mul_one]
    intro i _
    rw [orthonormal_iff_ite.1 (lieBasis N).orthonormal, if_pos rfl]
  · intro β _ hβ
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hβ
    rw [Finset.prod_eq_zero (Finset.mem_univ i), mul_zero]
    rw [orthonormal_iff_ite.1 (lieBasis N).orthonormal, if_neg hi]
  · intro h
    exact absurd (Finset.mem_univ α) h

/-- The torus coefficients converge to those of `ℤ⁴`. -/
theorem tendsto_coeff {K : Construction N ε} (hy : Hyps N ε K) {q : ℕ}
    (W : Fin (q + 1) → LocalAction N c Cj) (hW : ∃ C : ℝ, SecondDerivBounds (W 0).toLocalTerms C)
    (H : HaarChart N) (h d : ℕ) (hd : 1 ≤ d) (es : Fin d → Link ℤ) (α : Fin d → LieIdx N) :
    Tendsto (fun Lc : ℕ+ => GprimeT K H q (W 0).kernel (actionForms W) Lc (K.fineSide Lc) h d
        (fun i => (projLink Lc (es i), α i))) atTop
      (𝓝 (GprimeZ K H q (W 0).kernel (actionForms W) h d es (fun i => lieBasis N (α i)))) := by
  by_cases h01 : h = 0 ∧ d = 1
  · obtain ⟨rfl, rfl⟩ := h01
    rw [gprime_one hy W hW H 0]
    have : ∀ Lc : ℕ+, GprimeT K H q (W 0).kernel (actionForms W) Lc (K.fineSide Lc) 0 1
        (fun i => (projLink Lc (es i), α i)) = 0 := fun Lc => by
      simp [GprimeT, primeCoord]
    simp only [this]
    exact tendsto_const_nhds
  · have hcl := class_of hy.hDN W hW
    have hm : Matches (d + 2 * h - 2) d := ⟨hd, by omega, by omega⟩
    refine (hy.tendsto W hW H h d es (fun i => lieBasis N (α i))).congr fun Lc => ?_
    rw [dirDeriv_torusPj K hy.hHG.2.1 W H Lc hcl hm, Lib.Taylor.toForm_apply]
    have e : (d + 2 * h - 2 + 2 - d) / 2 = h := by omega
    rw [e]
    exact sum_basis_prod (fun β => GprimeT K H q (W 0).kernel (actionForms W) Lc (K.fineSide Lc) h d
      (fun i => (projLink Lc (es i), β i))) α

/-- **Gauge invariance of `G'_{h,·}` on `ℤ⁴`.** -/
theorem gaugeInv_coeff {K : Construction N ε} (hy : Hyps N ε K) {q : ℕ}
    (W : Fin (q + 1) → LocalAction N c Cj) (hW : ∃ C : ℝ, SecondDerivBounds (W 0).toLocalTerms C)
    (H : HaarChart N) (h n : ℕ) (hn : 1 ≤ n) (A : Link ℤ →₀ Lie N) (φ : Pt ℤ →₀ Lie N) (u : ℕ)
    (hu : u ≤ n) :
    taylorCoeff u (fun z : ℝ => ∑ l ∈ Icc 1 n, ((l.factorial : ℝ))⁻¹ *
      ((GprimeZ K H q (W 0).kernel (actionForms W) h l).evalOn (gaugeSupp A φ)
          (gaugeLie (z • ⇑A) (z • ⇑φ)) -
        (GprimeZ K H q (W 0).kernel (actionForms W) h l).evalOn (gaugeSupp A φ) (z • ⇑A))) = 0 := by
  have hN : 0 < N := by have := K.two_le_N; omega
  rw [target_eq, taylorCoeff_Phi hN]
  obtain ⟨m₀, hm₀⟩ := proj_injOn (curvePts A φ)
  set mT : ℕ+ → (d : ℕ) → (Fin d → Link ℤ) → (Fin d → LieIdx N) → ℝ := fun Lc d es α =>
    GprimeT K H q (W 0).kernel (actionForms W) Lc (K.fineSide Lc) h d (fun i => (projLink Lc (es i), α i))
  have hT : ∀ Lc : ℕ+, m₀ ≤ (Lc : ℕ) → LinM A φ n u (mT Lc) = 0 := by
    intro Lc hLc
    rw [← taylorCoeff_Phi hN, ← torus_eq K H W Lc A φ (hm₀ Lc hLc) h n]
    exact torus_gaugeInv K hy W hW H Lc (projFieldZ Lc A) (projPt Lc φ) h n hn u hu
  have hlim : Tendsto (fun Lc => LinM A φ n u (mT Lc)) atTop
      (𝓝 (LinM A φ n u (fun d es α => GprimeZ K H q (W 0).kernel (actionForms W) h d es
        (fun i => lieBasis N (α i))))) := by
    unfold LinM
    refine tendsto_finsetSum _ fun d hd => ?_
    refine Tendsto.const_mul _ (tendsto_finsetSum _ fun es _ => tendsto_finsetSum _ fun α _ => ?_)
    exact (tendsto_coeff hy W hW H h d (Finset.mem_Icc.1 hd).1 es α).mul_const _
  refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop (Nat.succPNat m₀)] with Lc hLc
  have : ((Nat.succPNat m₀ : ℕ+) : ℕ) ≤ Lc := hLc
  rw [Nat.succPNat_coe] at this
  exact (hT Lc (by omega)).symm

theorem gaugeInvUpTo_zero (n : ℕ) (hn : 1 ≤ n) : GaugeInvUpTo n (0 : (l : ℕ) → Form N l) := by
  refine ⟨hn, fun l _ _ σ es X => rfl, fun A φ u _ => ?_⟩
  simp [Form.evalOn, taylorCoeff]

/-- **l.output (ii).** -/
theorem partII {K : Construction N ε} (hy : Hyps N ε K) (hGD : _root_.YMFlow.M2.GaugeDiff.Stmt N) :
    _root_.YMFlow.M2.Output.PartII N ε K := by
  intro q c Cj W hW H h n hn
  have hinv : ∀ n, 1 ≤ n → GaugeInvUpTo n (fun l => GprimeZ K H q (W 0).kernel (actionForms W) h l) :=
    fun n hn => ⟨hn, fun l _ _ => gprime_symm hy W hW H h l,
      fun A φ u hu => gaugeInv_coeff hy W hW H h n hn A φ u hu⟩
  refine ⟨hinv n hn, ?_⟩
  have hobs := hGD.2 2 (by norm_num) _ _ (hinv 2 (by norm_num)) (gaugeInvUpTo_zero 2 (by norm_num))
    fun l hl1 hl2 => by
      obtain rfl : l = 1 := by omega
      rw [gprime_one hy W hW H h]
      rfl
  simpa using hobs

end YMFlow.M2.Proofs.Output
