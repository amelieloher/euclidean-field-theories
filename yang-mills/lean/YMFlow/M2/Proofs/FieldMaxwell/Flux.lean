module

public import YMFlow.M2.Proofs.FieldMaxwell.Decay
import YMFlow.Lib.Gaussian.Gaussian05
import YMFlow.Lib.LatticeSym.LatticeSym04

/-!
# l.fieldmaxwell: the flux identity

From `𝔣_2(∇φ, A) = 0` for finitely supported `φ`, `A`: for every link `e'`,
`Σ_w 𝔣_2((w,2), e')[Z, Y] = 0` (the field `x ↦ x_2 Z` has the gradient `Z` on the links of
direction 2; summation by parts against the weight `x_2`).
-/

public section

noncomputable section

namespace YMFlow.M2.Proofs.FieldMaxwell

open YMFlow

variable {N : ℕ}

/-! ## Bilinear evaluation -/

theorem vec2_sub_left (M : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Lie N) ℝ) (u v Y : Lie N) :
    M ![u - v, Y] = M ![u, Y] - M ![v, Y] := by
  have h : M (Function.update ![0, Y] 0 (u - v)) =
      M (Function.update ![0, Y] 0 u) - M (Function.update ![0, Y] 0 v) :=
    M.map_update_sub _ _ _ _
  have e : ∀ w : Lie N, Function.update ![0, Y] 0 w = ![w, Y] := fun w => by
    funext i; fin_cases i <;> simp
  rwa [e, e, e] at h

theorem vec2_ite_left (M : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Lie N) ℝ) (p : Prop)
    [Decidable p] (Z Y : Lie N) : M ![if p then Z else 0, Y] = if p then M ![Z, Y] else 0 := by
  split_ifs
  · rfl
  · exact M.map_coord_zero 0 (by simp)

theorem abs_vec2_le (M : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Lie N) ℝ) (U V : Lie N) :
    ‖M ![U, V]‖ ≤ ‖M‖ * (‖U‖ * ‖V‖) := by
  have h := M.le_opNorm ![U, V]
  simpa [Fin.prod_univ_two] using h

/-! ## `evalFin` as a series -/

private theorem evalFin_single_right (F : Form N 2) (a : Link ℤ →₀ Lie N) (e' : Link ℤ) (Y : Lie N) :
    F.evalFin ![a, Finsupp.single e' Y] = ∑' e, F ![e, e'] ![a e, Y] := by
  classical
  rw [Lib.Gaussian.evalFin_eq_tsum]
  have hinj : Function.Injective (fun e : Link ℤ => (![e, e'] : Fin 2 → Link ℤ)) := fun e₁ e₂ h => by
    simpa using congrFun h 0
  rw [← hinj.tsum_eq]
  · congr 1
    funext e
    congr 1
    funext i
    fin_cases i <;> simp
  · intro es hes
    rw [Function.mem_support] at hes
    by_cases h : es 1 = e'
    · refine ⟨es 0, ?_⟩
      funext i
      fin_cases i <;> simp [h]
    · exfalso
      apply hes
      apply (F es).map_coord_zero 1
      simp [Ne.symm h]

/-- A function supported on the range of an injective map from `Dir` is summable, with the finite sum. -/
private theorem tsum_dir {f : Link ℤ → ℝ} {g : Dir → Link ℤ} (hg : Function.Injective g)
    (hf : ∀ e, f e ≠ 0 → e ∈ Set.range g) : Summable f ∧ ∑' e, f e = ∑ i, f (g i) := by
  have hf' : ∀ e ∉ Set.range g, f e = 0 := fun e he => by
    by_contra h
    exact he (hf e h)
  refine ⟨(hg.summable_iff hf').1 (Summable.of_finite), ?_⟩
  rw [← hg.tsum_eq (fun e he => hf e he), tsum_fintype]

/-- The divergence of `𝔣_2(·, e')` vanishes: `Σ_i h(x - e_i, i) = Σ_i h(x, i)`. -/
private theorem div_free (F : Form N 2) (hgrad : ∀ (φ : Pt ℤ →₀ Lie N) (A : Link ℤ →₀ Lie N),
    F.evalFin ![gradFin φ, A] = 0) (x : Pt ℤ) (e' : Link ℤ) (Z Y : Lie N) :
    ∑ i : Dir, F ![(x - unit i, i), e'] ![Z, Y] = ∑ i : Dir, F ![(x, i), e'] ![Z, Y] := by
  classical
  have h := hgrad (Finsupp.single x Z) (Finsupp.single e' Y)
  rw [evalFin_single_right] at h
  simp only [gradFin_apply, grad, Finsupp.single_apply, vec2_sub_left, vec2_ite_left] at h
  have hA := tsum_dir (f := fun e : Link ℤ => if x = e.tgt then F ![e, e'] ![Z, Y] else 0)
    (g := fun i => (x - unit i, i)) (fun i j hij => (Prod.ext_iff.1 hij).2) (fun e he => by
      refine ⟨e.2, ?_⟩
      have hx : x = e.tgt := by by_contra hc; exact he (if_neg hc)
      simp [hx, Link.tgt])
  have hB := tsum_dir (f := fun e : Link ℤ => if x = e.1 then F ![e, e'] ![Z, Y] else 0)
    (g := fun i => (x, i)) (fun i j hij => (Prod.ext_iff.1 hij).2) (fun e he => by
      refine ⟨e.2, ?_⟩
      have hx : x = e.1 := by by_contra hc; exact he (if_neg hc)
      simp [hx])
  rw [hA.1.tsum_sub hB.1, hA.2, hB.2, sub_eq_zero] at h
  simpa [Link.tgt] using h

private theorem flux_abstract (h : Dir → Pt ℤ → ℝ) (hD : ∀ x, ∑ i, h i (x - unit i) = ∑ i, h i x)
    (h0 : ∀ i, Summable (h i)) (h1 : ∀ i, Summable fun w : Pt ℤ => ((w 1 : ℤ) : ℝ) * h i w) :
    ∑' w, h 1 w = 0 := by
  have hshift : ∀ i : Dir, (fun x : Pt ℤ => ((x 1 : ℤ) : ℝ) * h i (x - unit i)) ∘ (Equiv.addRight (unit i))
      = fun w => ((w 1 : ℤ) : ℝ) * h i w + (((unit i : Pt ℤ) 1 : ℤ) : ℝ) * h i w := by
    intro i
    funext w
    simp only [Function.comp, Equiv.coe_addRight, add_sub_cancel_right, Pi.add_apply, Int.cast_add]
    ring
  have hs1 : ∀ i : Dir, Summable fun x : Pt ℤ => ((x 1 : ℤ) : ℝ) * h i (x - unit i) := by
    intro i
    rw [← (Equiv.addRight (unit i)).summable_iff, hshift]
    exact (h1 i).add ((h0 i).mul_left _)
  have hzero : ∑' x : Pt ℤ, ∑ i : Dir, (((x 1 : ℤ) : ℝ) * h i (x - unit i) - ((x 1 : ℤ) : ℝ) * h i x)
      = 0 := by
    have : ∀ x : Pt ℤ,
        ∑ i : Dir, (((x 1 : ℤ) : ℝ) * h i (x - unit i) - ((x 1 : ℤ) : ℝ) * h i x) = 0 := by
      intro x
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hD x, sub_self]
    simp [this]
  rw [Summable.tsum_finsetSum (fun i _ => (hs1 i).sub (h1 i))] at hzero
  have hterm : ∀ i : Dir, ∑' x : Pt ℤ, (((x 1 : ℤ) : ℝ) * h i (x - unit i) - ((x 1 : ℤ) : ℝ) * h i x)
      = (((unit i : Pt ℤ) 1 : ℤ) : ℝ) * ∑' w, h i w := by
    intro i
    rw [(hs1 i).tsum_sub (h1 i), ← (Equiv.addRight (unit i)).tsum_eq
      (fun x : Pt ℤ => ((x 1 : ℤ) : ℝ) * h i (x - unit i))]
    rw [show (∑' c, ((((Equiv.addRight (unit i)) c 1 : ℤ) : ℝ) *
        h i ((Equiv.addRight (unit i)) c - unit i))) =
        ∑' c, ((fun x : Pt ℤ => ((x 1 : ℤ) : ℝ) * h i (x - unit i)) ∘ (Equiv.addRight (unit i))) c
        from rfl, hshift, (h1 i).tsum_add ((h0 i).mul_left _), (h0 i).tsum_mul_left]
    ring
  rw [Finset.sum_congr rfl (fun i _ => hterm i)] at hzero
  simpa [unit, Pi.single_apply] using hzero

/-- **The flux identity** `Σ_w h((w,2)) = 0`, `h(e) = F(e, e')[Z, Y]`. -/
theorem flux (F : Form N 2) (hgrad : ∀ (φ : Pt ℤ →₀ Lie N) (A : Link ℤ →₀ Lie N),
    F.evalFin ![gradFin φ, A] = 0) (e' : Link ℤ) (Z Y : Lie N)
    (h0 : ∀ i : Dir, Summable fun w : Pt ℤ => F ![(w, i), e'] ![Z, Y])
    (h1 : ∀ i : Dir, Summable fun w : Pt ℤ => ((w 1 : ℤ) : ℝ) * F ![(w, i), e'] ![Z, Y]) :
    ∑' w : Pt ℤ, F ![(w, 1), e'] ![Z, Y] = 0 :=
  flux_abstract (fun i w => F ![(w, i), e'] ![Z, Y]) (fun x => div_free F hgrad x e' Z Y) h0 h1

/-- The flux identity for a density, first slot. -/
theorem flux_left {f : (l : ℕ) → Form N l} (hf : IsDensity f)
    (hgrad : ∀ (φ : Pt ℤ →₀ Lie N) (A : Link ℤ →₀ Lie N), (f 2).evalFin ![gradFin φ, A] = 0)
    (e' : Link ℤ) (Z Y : Lie N) : ∑' w : Pt ℤ, f 2 ![(w, 1), e'] ![Z, Y] = 0 := by
  have hinj : ∀ i : Dir, Function.Injective (fun w : Pt ℤ => (![(w, i), e'] : Fin 2 → Link ℤ)) :=
    fun i w₁ w₂ h => by simpa using congrFun h 0
  refine flux (f 2) hgrad e' Z Y (fun i => ?_) (fun i => ?_)
  · refine summable_of_le_wt hf (hinj i) (‖Z‖ * ‖Y‖) (fun w => ?_)
    have h1 := abs_vec2_le (f 2 ![(w, i), e']) Z Y
    have h2 := one_le_wt (![(w, i), e'] : Fin 2 → Link ℤ)
    have h3 : 0 ≤ ‖f 2 ![(w, i), e']‖ := ContinuousMultilinearMap.opNorm_nonneg _
    have h4 : 0 ≤ ‖Z‖ * ‖Y‖ := by positivity
    calc _ ≤ ‖f 2 ![(w, i), e']‖ * (‖Z‖ * ‖Y‖) := h1
      _ ≤ wt ![(w, i), e'] * (‖f 2 ![(w, i), e']‖ * (‖Z‖ * ‖Y‖)) :=
          le_mul_of_one_le_left (by positivity) h2
      _ = _ := by ring
  · refine summable_of_le_wt hf (hinj i) (‖Z‖ * ‖Y‖) (fun w => ?_)
    have h1 := abs_vec2_le (f 2 ![(w, i), e']) Z Y
    have h2 := pdist_le_wt (![(w, i), e'] : Fin 2 → Link ℤ) 0
    simp only [Matrix.cons_val_zero] at h2
    have h5 := Lib.LatticeSym.abs_le_pdist w 1
    have h3 : 0 ≤ ‖f 2 ![(w, i), e']‖ := ContinuousMultilinearMap.opNorm_nonneg _
    have h4 : 0 ≤ ‖Z‖ * ‖Y‖ := by positivity
    rw [norm_mul, Real.norm_eq_abs]
    calc _ ≤ wt ![(w, i), e'] * (‖f 2 ![(w, i), e']‖ * (‖Z‖ * ‖Y‖)) :=
          mul_le_mul (h5.trans h2) h1 (norm_nonneg _) (wt_nonneg _)
      _ = _ := by ring

/-- The flux identity for a density, second slot (by symmetry). -/
theorem flux_right {f : (l : ℕ) → Form N l} (hf : IsDensity f)
    (hgrad : ∀ (φ : Pt ℤ →₀ Lie N) (A : Link ℤ →₀ Lie N), (f 2).evalFin ![gradFin φ, A] = 0)
    (e' : Link ℤ) (Y Z : Lie N) : ∑' w : Pt ℤ, f 2 ![e', (w, 1)] ![Y, Z] = 0 := by
  have hs := (hf 2 (by norm_num)).1
  have : ∀ w : Pt ℤ, f 2 ![e', (w, 1)] ![Y, Z] = f 2 ![(w, 1), e'] ![Z, Y] := fun w => by
    rw [← hs (Equiv.swap 0 1) ![e', (w, 1)] ![Y, Z]]
    have e1 : (![e', (w, 1)] ∘ Equiv.swap 0 1 : Fin 2 → Link ℤ) = ![(w, 1), e'] := by
      funext i; fin_cases i <;> rfl
    have e2 : (![Y, Z] ∘ Equiv.swap 0 1 : Fin 2 → Lie N) = ![Z, Y] := by
      funext i; fin_cases i <;> rfl
    rw [e1, e2]
  simp_rw [this]
  exact flux_left hf hgrad e' Z Y

end YMFlow.M2.Proofs.FieldMaxwell
