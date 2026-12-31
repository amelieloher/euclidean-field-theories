module

public import YMFlow.M3.Proofs.FieldEnergyS.GContr
public import YMFlow.Lib.Laplace.Laplace03
public import YMFlow.Lib.Ward.RAA1

/-!
# l.fieldenergy, Part B: the vertices of the actions at `Ã^{(1)}` and the vertex with `d = 0` (B:55, B:67)

`wZ_A1`: at the coefficients of `t ↦ tÃ^{(1)}` the limit of one term is the Taylor coefficient of the term along `Ũ^{(t)}`.
`act_A1`: the sum of the limits is the coefficient of `actionDerivZ`. `onX_cell`: the action restricted to a bounded set of
points converges along paths; `cell_A1`: for the cell at the origin the limit is the coefficient of `Σ_x W°(θ_xŨ^{(t)})`.
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped Classical

namespace YMFlow.M3.Proofs.FieldEnergyS

open YMFlow.Lib.Taylor (phiT rB aT)

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

/-! ## The vertex with `d = 0` -/

theorem dirDeriv_zero_order {R : Type} [DecidableEq R] (F : Field R (Lie N) → ℝ) (es : Fin 0 → Link R) (Ys : Fin 0 → Lie N) :
    dirDeriv F 0 es Ys = F 0 := by
  unfold dirDeriv; simp

theorem expMul_zero' {R : Type} (U : Field R (SU N)) : expMul (0 : Field R (Lie N)) U = U := by
  funext e; simp [expMul, YMFlow.Lib.SUChart.expSU_zero']

/-- **The action over a bounded set of points along paths.** -/
theorem onX_cell (W : LocalTerms N c Cj) {L : ℕ → ℕ+} {hL : Tendsto (fun m => (L m : ℕ)) atTop atTop}
    {χ : ∀ m, Pt (Torus (L m)) → Prop} {χZ : Pt ℤ → Prop} (hχ : ∀ x, ∀ᶠ m in atTop, (χ m (proj (L m) x) ↔ χZ x)) {B : ℝ}
    (hB : ∀ᶠ m in atTop, ∀ x, χ m x → (pdist x 0 : ℝ) ≤ B) {θ M : ℝ} {γ : ∀ m, ℝ → Field (Torus (L m)) (Lie N)}
    {u : ℕ → FLab N → ℝ} (p : YMFlow.Lib.Critical.FPath hL θ M γ u) (hθ : 0 ≤ θ) (hM : 0 ≤ M) (hc : 2 * (M * θ) ≤ c / 2) {n : ℕ} (hn : n ≤ 2) :
    (∀ᶠ m in atTop, ContDiffAt ℝ 2 (fun s => YMFlow.Lib.Critical.onX W (χ m) (expField (γ m s))) 0) ∧
    Tendsto (fun m => taylorCoeff n fun s => YMFlow.Lib.Critical.onX W (χ m) (expField (γ m s))) atTop
      (𝓝 (∑' q : Pt ℤ × Finset (Link ℤ), YMFlow.Lib.Critical.wZ W χZ u n (Fin.elim0 : Fin 0 → FLab N) q.1 q.2)) := by
  obtain ⟨δ, C, hδ, hC, hW, hJ⟩ := YMFlow.Lib.Critical.act_consts (N := N) (c := c) (Cj := Cj) 0
  have hMθ : 0 ≤ 2 * (M * θ) := by positivity
  set μ : ℝ := 2 * (M * θ)
  obtain ⟨E, hE, hF⟩ := YMFlow.Lib.Critical.wJ_star (d := 0) hL hδ hC (hW W) χ p.smooth hθ hM p.dec (le_refl μ) le_rfl (by simpa using hc) hn
  have hsum := YMFlow.Lib.Critical.summable_hW W (4 * (0 + 2)) (0 + 2)
  have h0 := YMFlow.Lib.Critical.hWg_nonneg W (4 * (0 + 2)) (0 + 2)
  have e0 : ∀ m s, YMFlow.Lib.Critical.onX W (χ m) (expField (γ m s)) = dirDeriv (fun A => YMFlow.Lib.Critical.onX W (χ m) (expMul A (expField (γ m s)))) 0
      (YMFlow.Lib.Critical.lk (Fin.elim0 : Fin 0 → FLabT (L m) N)) (YMFlow.Lib.Critical.bs (Fin.elim0 : Fin 0 → FLabT (L m) N)) := fun m s => by
    rw [dirDeriv_zero_order, expMul_zero']
  simp only [e0]
  refine ⟨?_, ?_⟩
  · filter_upwards [p.smooth, p.zero] with m h1 h2
    have h3 := (YMFlow.Lib.Critical.onX_vertex hδ hC (hW W) hJ (χ m) h1 h2 (Fin.elim0 : Fin 0 → FLabT (L m) N) (le_refl 2)).1
    exact ContDiffAt.comp (g := fun B : Field (Torus (L m)) (Lie N) =>
      dirDeriv (fun A => YMFlow.Lib.Critical.onX W (χ m) (expMul A (expField B))) 0 _ _) (0 : ℝ) (by rw [h2]; exact h3) h1
  have hb : ∀ᶠ m in atTop, ∀ x σ, |YMFlow.Lib.Critical.wJ W (χ m) (YMFlow.Lib.Critical.jetV (γ m)) n (Fin.elim0 : Fin 0 → FLabT (L m) N) x σ| ≤
      E * YMFlow.Lib.Critical.hWg W (4 * (0 + 2)) (0 + 2) σ * (Real.exp ((μ + 1) * B) * Real.exp (-(1 * (pdist x 0 : ℝ)))) := by
    filter_upwards [hF, hB] with m h1 h2 x σ
    by_cases hx : χ m x
    · refine (h1 _ x σ).trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hE (h0 σ)))
      rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp, zero_mul]
      have h3 := mul_le_mul_of_nonneg_left (h2 x hx) (by positivity : 0 ≤ μ + 1)
      linarith
    · unfold YMFlow.Lib.Critical.wJ
      rw [if_neg hx, abs_zero]
      exact mul_nonneg (mul_nonneg hE (h0 σ)) (by positivity)
  have hw : Summable fun q : Pt ℤ × Finset (Link ℤ) => (E * Real.exp ((μ + 1) * B)) *
      (Real.exp (-(1 * (pdist q.1 0 : ℝ))) * YMFlow.Lib.Critical.hWg W (4 * (0 + 2)) (0 + 2) q.2) :=
    ((YMFlow.Lib.Ward.summable_exp_pdist one_pos 0).mul_of_nonneg hsum (fun _ => (Real.exp_pos _).le) h0).mul_left _
  have ht := (YMFlow.Lib.Critical.qLft hL (Finset (Link ℤ))).tannery hw (fun q => mul_nonneg (mul_nonneg hE (Real.exp_pos _).le)
    (mul_nonneg (Real.exp_pos _).le (h0 _)))
    (F := fun m q => YMFlow.Lib.Critical.wJ W (χ m) (YMFlow.Lib.Critical.jetV (γ m)) n (Fin.elim0 : Fin 0 → FLabT (L m) N) q.1 q.2)
    (F' := fun q => YMFlow.Lib.Critical.wZ W χZ u n (Fin.elim0 : Fin 0 → FLab N) q.1 q.2) (by
      filter_upwards [hb] with m hm q
      refine (hm q.1 q.2).trans (le_of_eq ?_)
      have : pdist ((YMFlow.Lib.Critical.qLft hL (Finset (Link ℤ))).lf m q).1 0 = pdist q.1 0 := YMFlow.Lib.Critical.pdist_lft q.1
      rw [this]
      show _ = _ * (_ * YMFlow.Lib.Critical.hWg W (4 * (0 + 2)) (0 + 2) q.2)
      ring) fun q => by
        have h1 := YMFlow.Lib.Critical.wJ_tendsto hL W hχ p.smooth p.cvg hn (Fin.elim0 : Fin 0 → FLab N) q.1 q.2
        refine h1.congr fun m => ?_
        have : (fun r => (YMFlow.Lib.Critical.fSys N hL).pr m ((Fin.elim0 : Fin 0 → FLab N) r)) = (Fin.elim0 : Fin 0 → FLabT (L m) N) :=
          Subsingleton.elim _ _
        rw [this]
        rfl
  refine ht.congr' ?_
  filter_upwards [hb, p.smooth, p.zero] with m hm h1 h2
  rw [(YMFlow.Lib.Critical.onX_vertex hδ hC (hW W) hJ (χ m) h1 h2 (Fin.elim0 : Fin 0 → FLabT (L m) N) hn).2]
  exact (YMFlow.Lib.Critical.star_tsum (F := fun m (is : Fin 0 → FLabT (L m) N) x S => YMFlow.Lib.Critical.wJ W (χ m) (YMFlow.Lib.Critical.jetV (γ m)) n is x S) hsum hm).symm

theorem norm_rB_cell (b : ℕ) (hb : 0 < b) {X : Lie N} (hX : ‖X‖ = 1) (S : Finset (Link ℤ)) (p : Pt ℤ) :
    ‖rB S p (aT b X)‖ ≤ (3 * (pdist p 0 : ℝ) + 4) * (1 + (dOrigin S : ℝ)) := by
  have h0 : (0 : ℝ) ≤ dOrigin S := Nat.cast_nonneg _
  have h0' : (0 : ℝ) ≤ pdist p 0 := Nat.cast_nonneg _
  refine YMFlow.Lib.Taylor.norm_rB_le S p _ (by positivity) fun l hl => ?_
  refine (YMFlow.Lib.Taylor.norm_aT_le b hb X hX _).trans ?_
  have h1 : pdist (l.1 + p) 0 ≤ pdist l.1 0 + pdist p 0 := by
    have h2 := YMFlow.Lib.LatticeSym.pdist_triangle (l.1 + p) p 0
    have h3 : pdist (l.1 + p) p = pdist l.1 0 := by unfold pdist; simp
    omega
  have h4 := YMFlow.Lib.Taylor.pdist_le_dOrigin hl
  have h5 : (pdist (l.1 + p) 0 : ℝ) ≤ dOrigin S + pdist p 0 := by exact_mod_cast h1.trans (by omega)
  show 3 * (pdist (l.1 + p) 0 : ℝ) + 1 ≤ _
  nlinarith [mul_nonneg h0 h0']

/-- The terms of `W°(θ_xŨ^{(t)})`. -/
theorem wcirc_deriv_le (K : Construction N ε) {X : Lie N} (hX : ‖X‖ = 1) (W : LocalTerms N c Cj) {δ C : ℝ} (hδ : 0 < δ)
    (hC : 0 ≤ C) (hW : YMFlow.Lib.Critical.WTB W 0 2 δ C) (hJ : YMFlow.Lib.Critical.WJ N 0 δ) (x : Pt ℤ) (S : Finset (Link ℤ)) (t₀ : ℝ) :
    ContDiffAt ℝ (2 : ℕ) (fun t => W.a S (translate x (magTilde K.b X t))) t₀ ∧ ∀ i ≤ 2,
      |iteratedDeriv i (fun t => W.a S (translate x (magTilde K.b X t))) t₀| ≤
        C * (3 * (pdist x 0 : ℝ) + 4) ^ 2 * YMFlow.Lib.Critical.wh W (4 * (0 + 2) + 2) (0 + 2) S := by
  have hb : 0 < K.b := lt_of_lt_of_le (by norm_num) K.three_le_b
  have e0 : (fun t => W.a S (translate x (magTilde K.b X t))) = fun t =>
      dirDeriv (fun A => W.a S (translate x (expMul A (magTilde K.b X t)))) 0 (Fin.elim0 : Fin 0 → Link ℤ)
        (Fin.elim0 : Fin 0 → Lie N) := by
    funext t; rw [dirDeriv_zero_order, expMul_zero']
  rw [e0]
  refine ⟨YMFlow.Lib.Critical.dterm_contDiff K X W 0 2 hδ hδ hW hJ _ _ (x, S) t₀, fun i hi => ?_⟩
  have h1 := YMFlow.Lib.Critical.dterm_line K X W 0 hδ hJ (Fin.elim0 : Fin 0 → Link ℤ) (Fin.elim0 : Fin 0 → Lie N) (x, S) t₀
  rw [h1.iteratedDeriv_eq i]
  have hcd := (hW S (translate x (magTilde K.b X t₀)) (YMFlow.Lib.Critical.βd S x (Fin.elim0 : Fin 0 → Link ℤ) (Fin.elim0 : Fin 0 → Lie N)) 0
    (by simpa using hδ) 2 le_rfl).1
  refine (YMFlow.Lib.Taylor.abs_iteratedDeriv_line_le hcd _ t₀ hi).trans ?_
  have h2 := (hW S (translate x (magTilde K.b X t₀)) (YMFlow.Lib.Critical.βd S x (Fin.elim0 : Fin 0 → Link ℤ) (Fin.elim0 : Fin 0 → Lie N)) 0
    (by simpa using hδ) i hi).2
  rw [Finset.univ_eq_empty, Finset.prod_empty, mul_one] at h2
  have h3 := norm_rB_cell K.b hb hX S x
  have h4 : (1 : ℝ) ≤ (3 * (pdist x 0 : ℝ) + 4) * (1 + (dOrigin S : ℝ)) := by
    have a1 : (0 : ℝ) ≤ pdist x 0 := Nat.cast_nonneg _
    have a2 : (0 : ℝ) ≤ dOrigin S := Nat.cast_nonneg _
    nlinarith [mul_nonneg a1 a2]
  have h5 : ‖rB S x (aT K.b X)‖ ^ i ≤ ((3 * (pdist x 0 : ℝ) + 4) * (1 + (dOrigin S : ℝ))) ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) h3 i).trans (pow_le_pow_right₀ h4 hi)
  refine (mul_le_mul h2 h5 (by positivity) (by positivity)).trans (le_of_eq ?_)
  unfold YMFlow.Lib.Critical.wh
  rw [mul_pow, pow_add _ (4 * (0 + 2)) 2]; ring

/-- The coefficients of `W°(θ_xŨ^{(t)})`. -/
theorem wcirc_A1 (K : Construction N ε) {X : Lie N} (hX : ‖X‖ = 1) (W : LocalTerms N c Cj) (χ : Pt ℤ → Prop) {n : ℕ}
    (hn : n ≤ 2) {x : Pt ℤ} (hx : χ x) :
    ContDiffAt ℝ 2 (fun t => Wcirc W (translate x (magTilde K.b X t))) 0 ∧
    (Summable fun S => YMFlow.Lib.Critical.wZ W χ (YMFlow.Lib.Critical.uA (aT K.b X)) n (Fin.elim0 : Fin 0 → FLab N) x S) ∧
    taylorCoeff n (fun t => Wcirc W (translate x (magTilde K.b X t))) =
      ∑' S, YMFlow.Lib.Critical.wZ W χ (YMFlow.Lib.Critical.uA (aT K.b X)) n (Fin.elim0 : Fin 0 → FLab N) x S := by
  obtain ⟨δ, C, hδ, hC, hW, hJ⟩ := YMFlow.Lib.Critical.act_consts (N := N) (c := c) (Cj := Cj) 0
  have h := fun S t₀ => wcirc_deriv_le K hX W hδ hC (hW W) hJ x S t₀
  set w : Finset (Link ℤ) → ℝ := fun S => C * (3 * (pdist x 0 : ℝ) + 4) ^ 2 * YMFlow.Lib.Critical.wh W (4 * (0 + 2) + 2) (0 + 2) S
  have hw : Summable w := (YMFlow.Lib.Critical.summable_wh W _ _).mul_left _
  have e1 : ∀ S, YMFlow.Lib.Critical.wZ W χ (YMFlow.Lib.Critical.uA (aT K.b X)) n (Fin.elim0 : Fin 0 → FLab N) x S =
      taylorCoeff n fun t => W.a S (translate x (magTilde K.b X t)) := fun S => by
    rw [YMFlow.Lib.Critical.wZ_A1 K X W χ hn, if_pos hx]
    simp only [dirDeriv_zero_order, expMul_zero']
  have hcd : ∀ S, ContDiff ℝ 2 fun t => W.a S (translate x (magTilde K.b X t)) := fun S =>
    contDiff_iff_contDiffAt.2 fun t₀ => (h S t₀).1
  have h2 := YMFlow.Lib.Taylor.taylorCoeff_tsum_Ward (fun S t => W.a S (translate x (magTilde K.b X t))) (fun _ => w) hcd
    (fun _ _ => hw) (fun i S t hi => by
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]; exact (h S t).2 i hi) n hn
  simp only [e1]
  refine ⟨?_, h2.2, h2.1⟩
  have h3 : ContDiff ℝ 2 fun t => ∑' S, W.a S (translate x (magTilde K.b X t)) := by
    refine contDiff_tsum (𝕜 := ℝ) (N := 2) (v := fun _ => w) (fun S => by exact_mod_cast hcd S) (fun _ _ => hw)
      fun i S t hi => ?_
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
    exact (h S t).2 i (by exact_mod_cast hi)
  exact h3.contDiffAt

theorem inCellB_iff (b : ℕ) (x : Pt ℤ) : InCellB b x ↔ x ∈ Finset.univ.image (Lib.Ward.cpt b) := by
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  refine ⟨fun h => ⟨fun i => ⟨(x i).toNat, by have := h i; omega⟩, funext fun i => ?_⟩, ?_⟩
  · have := h i
    show (((x i).toNat : ℕ) : ℤ) = x i
    omega
  · rintro ⟨y, rfl⟩ i
    have := (y i).2
    show 0 ≤ ((y i : ℕ) : ℤ) ∧ ((y i : ℕ) : ℤ) < b
    omega

theorem cellPt_inj (b : ℕ) : Function.Injective (Lib.Ward.cpt b) := fun x y h => funext fun i => Fin.ext (by
  have h1 : ((x i : ℕ) : ℤ) = ((y i : ℕ) : ℤ) := congrFun h i
  exact_mod_cast h1)

/-- **The vertex with `d = 0` at `Ã^{(1)}`.** -/
theorem cell_A1 (K : Construction N ε) {X : Lie N} (hX : ‖X‖ = 1) (W1 W2 : LocalAction N c Cj) {n : ℕ} (hn : n ≤ 2) :
    ∑' q : Pt ℤ × Finset (Link ℤ), YMFlow.Lib.Critical.wZ W2.toLocalTerms (InCellB K.b) (YMFlow.Lib.Critical.uA (aT K.b X)) n (Fin.elim0 : Fin 0 → FLab N) q.1 q.2 =
      taylorCoeff n (cellVertex K W1 W2 X .w2) := by
  set F : Pt ℤ → Finset (Link ℤ) → ℝ := fun x S =>
    YMFlow.Lib.Critical.wZ W2.toLocalTerms (InCellB K.b) (YMFlow.Lib.Critical.uA (aT K.b X)) n (Fin.elim0 : Fin 0 → FLab N) x S
  have hF0 : ∀ x ∉ Finset.univ.image (Lib.Ward.cpt K.b), ∀ S, F x S = 0 := fun x hx S => by
    rw [← inCellB_iff] at hx
    exact if_neg hx
  have hA := fun x (hx : InCellB K.b x) => wcirc_A1 K hX W2.toLocalTerms (InCellB K.b) hn hx
  have hs1 : ∀ x, Summable (F x) := fun x => by
    by_cases hx : InCellB K.b x
    · exact (hA x hx).2.1
    · rw [inCellB_iff] at hx
      exact summable_zero.congr fun S => (hF0 x hx S).symm
  have hs : Summable fun q : Pt ℤ × Finset (Link ℤ) => F q.1 q.2 := by
    have h3 : Summable fun q : Pt ℤ × Finset (Link ℤ) => |F q.1 q.2| := by
      rw [summable_prod_of_nonneg fun _ => abs_nonneg _]
      refine ⟨fun x => (hs1 x).abs, summable_of_ne_finset_zero (s := Finset.univ.image (Lib.Ward.cpt K.b)) fun x hx => ?_⟩
      simp only [hF0 x hx, abs_zero, tsum_zero]
    exact h3.of_abs
  rw [hs.tsum_prod' hs1, tsum_eq_sum (s := Finset.univ.image (Lib.Ward.cpt K.b)) fun x hx => by simp only [hF0 x hx, tsum_zero],
    Finset.sum_image fun a _ b _ h => cellPt_inj K.b h]
  have hc : ∀ x : Dir → Fin K.b, InCellB K.b (Lib.Ward.cpt K.b x) := fun x =>
    (inCellB_iff _ _).2 (Finset.mem_image_of_mem _ (Finset.mem_univ x))
  show _ = taylorCoeff n fun t => ∑ x : Dir → Fin K.b, Wcirc W2.toLocalTerms (translate (Lib.Ward.cpt K.b x) (magTilde K.b X t))
  rw [YMFlow.Lib.Taylor.taylorCoeff_sum_Output _ _ _ fun x _ => (hA _ (hc x)).1.of_le (by exact_mod_cast hn)]
  exact Finset.sum_congr rfl fun x _ => (hA _ (hc x)).2.2.symm

end YMFlow.M3.Proofs.FieldEnergyS
