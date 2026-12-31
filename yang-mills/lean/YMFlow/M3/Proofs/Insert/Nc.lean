module

public import YMFlow.M3.Proofs.Insert.Nb

/-!
# l.insert, helper: the moments of `K₀` and `K₁`

The `𝒟𝒟*` part of `Φ(f,e)` is `Σ_{x ∈ ∂f} s_f(x)s_e(x)E(b t)`; summed against `G(e)` over the links of direction `i` it
gives `Σ_{x ∈ ∂f} s_f(x)(G(x - e_i, i) - G(x, i))` (`tsum_DD`). For `f = (0,i'')`, `u = ½e_{i''}`, `w = ½e_i`, the four
links give `d = ±u ± w`. With the moments of `Φ` (x.spin, `moments0`, `moments1`):
`Σ_e K₀(f,e)P(d) = δ(-2[i = i'']Σ_a a₂(a,a) + a₂(i'',i) + a₂(i,i''))` and `Σ_e K₁(f,e)(a₀ + a₁·d) = -(3/2)a₀Ω_{i''i}A`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Insert

open YMFlow YMFlow.M3 YMFlow.LocalTerms

variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

/-! ## Sums against `s_e(x)` -/

theorem wv_sg_zero (i : Dir) (x : Pt ℤ) {e : Link ℤ} (he : e ∉ ({(x - unit i, i), (x, i)} : Finset (Link ℤ))) :
    YMFlow.Lib.OneStep.wv i e * YMFlow.Lib.Taylor.sg e x = 0 := by
  obtain ⟨y, k⟩ := e
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or, not_and] at he
  unfold YMFlow.Lib.OneStep.wv YMFlow.Lib.Taylor.sg
  by_cases hk : k = i
  · subst hk
    have h1 : ¬ x = y + unit k := fun h => he.1 (by rw [h]; abel) rfl
    have h2 : ¬ x = y := fun h => he.2 h.symm rfl
    simp only [Link.tgt, h1, h2, if_false, sub_self, mul_zero]
  · simp [hk]

theorem summable_wv_sg (i : Dir) (x : Pt ℤ) (G : Link ℤ → ℝ) : Summable fun e => YMFlow.Lib.OneStep.wv i e * YMFlow.Lib.Taylor.sg e x * G e :=
  summable_of_ne_finset_zero (s := {(x - unit i, i), (x, i)}) fun e he => by rw [wv_sg_zero i x he, zero_mul]

theorem tsum_wv_sg (i : Dir) (x : Pt ℤ) (G : Link ℤ → ℝ) :
    ∑' e, YMFlow.Lib.OneStep.wv i e * YMFlow.Lib.Taylor.sg e x * G e = G (x - unit i, i) - G (x, i) := by
  have hne : ((x - unit i, i) : Link ℤ) ≠ (x, i) := by
    intro h
    have h1 : x - unit i = x := congrArg Prod.fst h
    exact YMFlow.Lib.Misc.unit_ne_zero i (sub_eq_self.1 h1)
  have hx1 : x - unit i + unit i = x := by abel
  have hx2 : ¬ x = x - unit i := fun h => YMFlow.Lib.Misc.unit_ne_zero i (sub_eq_self.1 h.symm)
  have hx3 : ¬ x = x + unit i := fun h => YMFlow.Lib.Misc.unit_ne_zero i (by
    have := congrArg (fun y => y - x) h; simpa using this.symm)
  rw [tsum_eq_sum (s := {(x - unit i, i), (x, i)}) fun e he => by rw [wv_sg_zero i x he, zero_mul],
    Finset.sum_pair hne]
  simp only [YMFlow.Lib.OneStep.wv, YMFlow.Lib.Taylor.sg, Link.tgt, hx1, hx2, hx3, if_true, if_false]
  ring

theorem tsum_DD (i : Dir) (f : Link ℤ) (H : Pt ℤ → Link ℤ → ℝ) :
    ∑' e, YMFlow.Lib.OneStep.wv i e * (∑ x ∈ ({f.1, f.tgt} : Finset (Pt ℤ)), YMFlow.Lib.Taylor.sg f x * YMFlow.Lib.Taylor.sg e x * H x e) =
      ∑ x ∈ ({f.1, f.tgt} : Finset (Pt ℤ)), YMFlow.Lib.Taylor.sg f x * (H x (x - unit i, i) - H x (x, i)) := by
  have h : ∀ e, YMFlow.Lib.OneStep.wv i e * (∑ x ∈ ({f.1, f.tgt} : Finset (Pt ℤ)), YMFlow.Lib.Taylor.sg f x * YMFlow.Lib.Taylor.sg e x * H x e) =
      ∑ x ∈ ({f.1, f.tgt} : Finset (Pt ℤ)), YMFlow.Lib.Taylor.sg f x * (YMFlow.Lib.OneStep.wv i e * YMFlow.Lib.Taylor.sg e x * H x e) := by
    intro e
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  simp only [h]
  rw [Summable.tsum_finsetSum fun x _ => (summable_wv_sg i x _).mul_left _]
  exact Finset.sum_congr rfl fun x _ => by rw [tsum_mul_left, tsum_wv_sg]

theorem summable_DD (i : Dir) (f : Link ℤ) (H : Pt ℤ → Link ℤ → ℝ) :
    Summable fun e => YMFlow.Lib.OneStep.wv i e * (∑ x ∈ ({f.1, f.tgt} : Finset (Pt ℤ)), YMFlow.Lib.Taylor.sg f x * YMFlow.Lib.Taylor.sg e x * H x e) := by
  have h : ∀ e, YMFlow.Lib.OneStep.wv i e * (∑ x ∈ ({f.1, f.tgt} : Finset (Pt ℤ)), YMFlow.Lib.Taylor.sg f x * YMFlow.Lib.Taylor.sg e x * H x e) =
      ∑ x ∈ ({f.1, f.tgt} : Finset (Pt ℤ)), YMFlow.Lib.Taylor.sg f x * (YMFlow.Lib.OneStep.wv i e * YMFlow.Lib.Taylor.sg e x * H x e) := by
    intro e
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  simp only [h]
  exact summable_sum fun x _ => (summable_wv_sg i x _).mul_left _

/-! ## The link `(0,i'')` -/

theorem ptR_sub (x y : Pt ℤ) : ptR (x - y) = ptR x - ptR y := by
  funext a; simp [ptR]

theorem ptR_unit (i : Dir) : ptR (unit i) = (2 : ℝ) • hv i := by
  funext a
  simp only [ptR, unit, hv, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
  split_ifs <;> norm_num

theorem dv_lk0 (i'' : Dir) (y : Pt ℤ) (i : Dir) : YMFlow.Lib.Misc.dv (Lib.Laplace.eO i'') (y, i) = hv i'' - ptR y - hv i := by
  funext a
  simp only [YMFlow.Lib.Misc.dv, midpt, Lib.Laplace.eO, ptR, hv, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, Int.cast_zero]
  ring

theorem lk0_tgt (i'' : Dir) : (Lib.Laplace.eO i'').tgt = unit i'' := by
  simp [Lib.Laplace.eO, Link.tgt]

theorem sum_lk0 {M : Type*} [AddCommMonoid M] (i'' : Dir) (g : Pt ℤ → M) :
    ∑ x ∈ ({(Lib.Laplace.eO i'').1, (Lib.Laplace.eO i'').tgt} : Finset (Pt ℤ)), g x = g 0 + g (unit i'') := by
  rw [Finset.sum_pair (YMFlow.Lib.Torus.tgt_ne _).symm, lk0_tgt]
  rfl

theorem sg_lk0_zero (i'' : Dir) : YMFlow.Lib.Taylor.sg (Lib.Laplace.eO i'') 0 = -1 := by
  have h : ¬ (0 : Pt ℤ) = unit i'' := fun h => YMFlow.Lib.Misc.unit_ne_zero i'' h.symm
  unfold YMFlow.Lib.Taylor.sg
  rw [lk0_tgt, if_neg h]
  simp [Lib.Laplace.eO]

theorem sg_lk0_unit (i'' : Dir) : YMFlow.Lib.Taylor.sg (Lib.Laplace.eO i'') (unit i'') = 1 := by
  have h : ¬ (unit i'' : Pt ℤ) = (Lib.Laplace.eO i'').1 := YMFlow.Lib.Misc.unit_ne_zero i''
  unfold YMFlow.Lib.Taylor.sg
  rw [lk0_tgt, if_pos rfl, if_neg h]
  norm_num

/-- The four links of direction `i` at the ends of `(0,i'')`. -/
theorem tsum_DD_lk0 (i'' i : Dir) (H : Pt ℤ → Link ℤ → ℝ) :
    ∑' e, YMFlow.Lib.OneStep.wv i e * (∑ x ∈ ({(Lib.Laplace.eO i'').1, (Lib.Laplace.eO i'').tgt} : Finset (Pt ℤ)), YMFlow.Lib.Taylor.sg (Lib.Laplace.eO i'') x * YMFlow.Lib.Taylor.sg e x * H x e) =
      -(H 0 (0 - unit i, i) - H 0 (0, i)) + (H (unit i'') (unit i'' - unit i, i) - H (unit i'') (unit i'', i)) := by
  rw [tsum_DD, sum_lk0, sg_lk0_zero, sg_lk0_unit]
  ring

theorem dv_four (i'' i : Dir) :
    YMFlow.Lib.Misc.dv (Lib.Laplace.eO i'') (0 - unit i, i) = hv i'' + hv i ∧ YMFlow.Lib.Misc.dv (Lib.Laplace.eO i'') (0, i) = hv i'' - hv i ∧
      YMFlow.Lib.Misc.dv (Lib.Laplace.eO i'') (unit i'' - unit i, i) = -hv i'' + hv i ∧ YMFlow.Lib.Misc.dv (Lib.Laplace.eO i'') (unit i'', i) = -hv i'' - hv i := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · rw [dv_lk0]
    simp only [ptR_sub, Lib.Misc.ptR_zero, ptR_unit]
    module

/-! ## Polynomials at `±u ± w` -/

theorem pe_four (a0 : ℝ) (a1 : Dir → ℝ) (a2 : Dir → Dir → ℝ) (a3 : Dir → Dir → Dir → ℝ) (u w : Dir → ℝ) :
    -(pe a0 a1 a2 a3 (u + w) - pe a0 a1 a2 a3 (u - w)) + (pe a0 a1 a2 a3 (-u + w) - pe a0 a1 a2 a3 (-u - w)) =
      -4 * ∑ a, ∑ b, a2 a b * (u a * w b + w a * u b) := by
  simp only [pe, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Fin.sum_univ_four]
  ring

theorem sum_hv (a2 : Dir → Dir → ℝ) (i'' i : Dir) :
    ∑ a, ∑ b, a2 a b * (hv i'' a * hv i b + hv i a * hv i'' b) = (a2 i'' i + a2 i i'') / 4 := by
  simp only [hv_apply, mul_add, mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring


/-- The `𝒟𝒟*` part at order one: the exponents `b` at the four links. -/
theorem DD1_val (i'' i : Dir) (a0 : ℝ) (a1 : Dir → ℝ) :
    -(YMFlow.Lib.Taylor.bx (Lib.Laplace.eO i'') (0 - unit i, i) 0 * pe a0 a1 0 0 (YMFlow.Lib.Misc.dv (Lib.Laplace.eO i'') (0 - unit i, i)) -
        YMFlow.Lib.Taylor.bx (Lib.Laplace.eO i'') (0, i) 0 * pe a0 a1 0 0 (YMFlow.Lib.Misc.dv (Lib.Laplace.eO i'') (0, i))) +
      (YMFlow.Lib.Taylor.bx (Lib.Laplace.eO i'') (unit i'' - unit i, i) (unit i'') * pe a0 a1 0 0 (YMFlow.Lib.Misc.dv (Lib.Laplace.eO i'') (unit i'' - unit i, i)) -
        YMFlow.Lib.Taylor.bx (Lib.Laplace.eO i'') (unit i'', i) (unit i'') * pe a0 a1 0 0 (YMFlow.Lib.Misc.dv (Lib.Laplace.eO i'') (unit i'', i))) =
      a0 * (-(1 / 2) * OmegaM i'' i) := by
  fin_cases i <;> fin_cases i'' <;>
    simp [YMFlow.Lib.Taylor.bx, YMFlow.Lib.Taylor.rho, midpt, ptR, unit, Lib.Laplace.eO, YMFlow.Lib.Misc.dv, pe, Fin.sum_univ_four, Pi.single_apply, OmegaM] <;> ring

/-! ## The moments -/

/-- The symbol bounds of x.spin at the orders zero and one. -/
def SpinB (W : LocalTerms N c Cj) (X : Lie N) (C : ℕ → ℝ) : Prop :=
  ∀ (e : Link ℤ) (i' : Dir) (α β : LieIdx N) (m : ℕ) (k : Dir → ℝ), enorm4 k ≤ 1 →
    ‖iteratedFDeriv ℝ m (fun k => frameSymbol X linkSites linkSites (Kker W X + (Dker0 X).mul (Dker0 X).adj)
        (YMFlow.Lib.OneStep.wv i') 0 k e α β - if e.2 = i' ∧ α = β then (esq k : ℂ) else 0) k‖ ≤ C m * enorm4 k ^ (4 - m) ∧
    ‖iteratedFDeriv ℝ m (fun k => frameSymbol X linkSites linkSites (Kker W X + (Dker0 X).mul (Dker0 X).adj)
        (YMFlow.Lib.OneStep.wv i') 1 k e α β - ((-2 * OmegaM e.2 i' * adMat X α β : ℝ) : ℂ)) k‖ ≤ C m * enorm4 k ^ (2 - m)

theorem dom_weight2 (W : LocalTerms N c Cj) (f : Link ℤ) :
    ∀ M : ℕ, Summable fun e => 2 * YMFlow.Lib.Taylor.dom W f e * (1 + ‖YMFlow.Lib.Misc.dv f e‖) ^ M :=
  fun M => ((YMFlow.Lib.Taylor.summable_dom_weight W f M).mul_left 2).congr fun e => by simp only [YMFlow.Lib.Misc.dv]; ring

theorem abs_wv_cfM_le (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ ≤ 1) {q : ℕ} (hq : q ≤ 2) (i : Dir)
    (f e : Link ℤ) (β γ : LieIdx N) : |YMFlow.Lib.OneStep.wv i e * YMFlow.Lib.Series.cfM W X q f e β γ| ≤ 2 * YMFlow.Lib.Taylor.dom W f e := by
  rw [abs_mul]
  have h1 := YMFlow.Lib.Taylor.abs_tcM_Phi_le W hX f e hq β γ
  have h2 := YMFlow.Lib.OneStep.abs_wv_le i e
  have h3 := YMFlow.Lib.Taylor.dom_nonneg W f e
  have h4 : |YMFlow.Lib.OneStep.wv i e| * |YMFlow.Lib.Series.cfM W X q f e β γ| ≤ 1 * YMFlow.Lib.Taylor.dom W f e :=
    mul_le_mul h2 h1 (abs_nonneg _) zero_le_one
  linarith

theorem Kq0_apply (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ ≤ 1) (f e : Link ℤ) (β γ : LieIdx N) :
    Lib.Ward.Kq W X 0 f e β γ = YMFlow.Lib.Series.cfM W X 0 f e β γ -
      (∑ x ∈ ({f.1, f.tgt} : Finset (Pt ℤ)), YMFlow.Lib.Taylor.sg f x * YMFlow.Lib.Taylor.sg e x) * (if β = γ then 1 else 0) := by
  rw [Lib.Ward.Kq_eq W hX (by norm_num)]
  simp [Matrix.sum_apply, Matrix.one_apply]

theorem Kq1_apply (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ ≤ 1) (f e : Link ℤ) (β γ : LieIdx N) :
    Lib.Ward.Kq W X 1 f e β γ = YMFlow.Lib.Series.cfM W X 1 f e β γ -
      ∑ x ∈ ({f.1, f.tgt} : Finset (Pt ℤ)), YMFlow.Lib.Taylor.sg f x * YMFlow.Lib.Taylor.sg e x * (YMFlow.Lib.Taylor.bx f e x * adMat X β γ) := by
  rw [Lib.Ward.Kq_eq W hX (by norm_num)]
  simp [Matrix.sum_apply, mul_assoc]

/-- **The moments of `K₀`.** -/
theorem mom_K0 (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ ≤ 1) {C : ℕ → ℝ} (hS : SpinB W X C)
    (i'' i : Dir) (β γ : LieIdx N) (a0 : ℝ) (a1 : Dir → ℝ) (a2 : Dir → Dir → ℝ) (a3 : Dir → Dir → Dir → ℝ) :
    ∑' e, YMFlow.Lib.OneStep.wv i e * Lib.Ward.Kq W X 0 (Lib.Laplace.eO i'') e β γ * pe a0 a1 a2 a3 (YMFlow.Lib.Misc.dv (Lib.Laplace.eO i'') e) =
      (if β = γ then 1 else 0) * (-2 * (if i'' = i then 1 else 0) * ∑ a, a2 a a + a2 i'' i + a2 i i'') := by
  have hsplit : ∀ e, YMFlow.Lib.OneStep.wv i e * Lib.Ward.Kq W X 0 (Lib.Laplace.eO i'') e β γ * pe a0 a1 a2 a3 (YMFlow.Lib.Misc.dv (Lib.Laplace.eO i'') e) =
      YMFlow.Lib.OneStep.wv i e * YMFlow.Lib.Series.cfM W X 0 (Lib.Laplace.eO i'') e β γ * pe a0 a1 a2 a3 (YMFlow.Lib.Misc.dv (Lib.Laplace.eO i'') e) -
        (if β = γ then 1 else 0) * (YMFlow.Lib.OneStep.wv i e * (∑ x ∈ ({(Lib.Laplace.eO i'').1, (Lib.Laplace.eO i'').tgt} : Finset (Pt ℤ)),
          YMFlow.Lib.Taylor.sg (Lib.Laplace.eO i'') x * YMFlow.Lib.Taylor.sg e x * pe a0 a1 a2 a3 (YMFlow.Lib.Misc.dv (Lib.Laplace.eO i'') e))) := by
    intro e
    rw [Kq0_apply W hX, ← Finset.sum_mul]
    ring
  simp only [hsplit]
  have hr := fun e => abs_wv_cfM_le W hX (q := 0) (by norm_num) i (Lib.Laplace.eO i'') e β γ
  rw [Summable.tsum_sub (summable_pe (dom_weight2 W _) hr _ _ _ _)
      ((summable_DD i (Lib.Laplace.eO i'') fun _ e => pe a0 a1 a2 a3 (YMFlow.Lib.Misc.dv (Lib.Laplace.eO i'') e)).mul_left _),
    tsum_mul_left, tsum_pe (dom_weight2 W _) hr,
    tsum_DD_lk0 i'' i fun _ e => pe a0 a1 a2 a3 (YMFlow.Lib.Misc.dv (Lib.Laplace.eO i'') e)]
  obtain ⟨m0, m1, m2, m3⟩ := YMFlow.Lib.Series.moments0 W hX i (Lib.Laplace.eO i'') β γ (fun m k hk => (hS (Lib.Laplace.eO i'') i β γ m k hk).1)
  obtain ⟨d1, d2, d3, d4⟩ := dv_four i'' i
  simp only [m0, m1, m2, m3, d1, d2, d3, d4]
  rw [pe_four, sum_hv]
  have hl : (Lib.Laplace.eO i'').2 = i'' := rfl
  simp only [hl, mul_zero, Finset.sum_const_zero, add_zero, zero_add, mul_ite, mul_one]
  by_cases hb : β = γ <;> by_cases hi : i'' = i <;> simp [hb, hi, ← Finset.sum_mul] <;> ring

/-- **The moments of `K₁`.** -/
theorem mom_K1 (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ ≤ 1) {C : ℕ → ℝ} (hS : SpinB W X C)
    (i'' i : Dir) (β γ : LieIdx N) (a0 : ℝ) (a1 : Dir → ℝ) :
    ∑' e, YMFlow.Lib.OneStep.wv i e * Lib.Ward.Kq W X 1 (Lib.Laplace.eO i'') e β γ * pe a0 a1 0 0 (YMFlow.Lib.Misc.dv (Lib.Laplace.eO i'') e) =
      a0 * (-(3 / 2) * OmegaM i'' i * adMat X β γ) := by
  have hsplit : ∀ e, YMFlow.Lib.OneStep.wv i e * Lib.Ward.Kq W X 1 (Lib.Laplace.eO i'') e β γ * pe a0 a1 0 0 (YMFlow.Lib.Misc.dv (Lib.Laplace.eO i'') e) =
      YMFlow.Lib.OneStep.wv i e * YMFlow.Lib.Series.cfM W X 1 (Lib.Laplace.eO i'') e β γ * pe a0 a1 0 0 (YMFlow.Lib.Misc.dv (Lib.Laplace.eO i'') e) -
        adMat X β γ * (YMFlow.Lib.OneStep.wv i e * (∑ x ∈ ({(Lib.Laplace.eO i'').1, (Lib.Laplace.eO i'').tgt} : Finset (Pt ℤ)),
          YMFlow.Lib.Taylor.sg (Lib.Laplace.eO i'') x * YMFlow.Lib.Taylor.sg e x * (YMFlow.Lib.Taylor.bx (Lib.Laplace.eO i'') e x * pe a0 a1 0 0 (YMFlow.Lib.Misc.dv (Lib.Laplace.eO i'') e)))) := by
    intro e
    rw [Kq1_apply W hX, mul_sub, sub_mul]
    congr 1
    simp only [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun x _ => by ring
  simp only [hsplit]
  have hr := fun e => abs_wv_cfM_le W hX (q := 1) (by norm_num) i (Lib.Laplace.eO i'') e β γ
  rw [Summable.tsum_sub (summable_pe (dom_weight2 W _) hr _ _ _ _)
      ((summable_DD i (Lib.Laplace.eO i'') fun x e => YMFlow.Lib.Taylor.bx (Lib.Laplace.eO i'') e x * pe a0 a1 0 0 (YMFlow.Lib.Misc.dv (Lib.Laplace.eO i'') e)).mul_left _),
    tsum_mul_left, tsum_pe (dom_weight2 W _) hr,
    tsum_DD_lk0 i'' i fun x e => YMFlow.Lib.Taylor.bx (Lib.Laplace.eO i'') e x * pe a0 a1 0 0 (YMFlow.Lib.Misc.dv (Lib.Laplace.eO i'') e), DD1_val]
  obtain ⟨m0, m1⟩ := YMFlow.Lib.Series.moments1 W hX i (Lib.Laplace.eO i'') β γ (fun m k hk => (hS (Lib.Laplace.eO i'') i β γ m k hk).2)
  have hl : (Lib.Laplace.eO i'').2 = i'' := rfl
  simp only [m0, m1, hl, Pi.zero_apply, zero_mul, Finset.sum_const_zero, mul_zero, add_zero]
  ring

end YMFlow.M3.Proofs.Insert
