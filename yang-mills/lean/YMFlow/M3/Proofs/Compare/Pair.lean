module

public import YMFlow.M3.Statements.Joint
public import YMFlow.Lib.Series.Series04
public import YMFlow.Lib.Taylor.Taylor06
public import YMFlow.Lib.Taylor.Taylor19
public import YMFlow.Lib.Torus.Torus05
public import YMFlow.Lib.Resolvent.XQ1

/-!
# l.compare, stage A: `𝒢_ϑ, 𝒩_ϑ` is a pair and the gauge variation of `(𝒢₋,𝒩₋)` by `ϑℳ₁`

B:549 ("since (e.pair) is affine, this is a pair") and Step 1 of B:722 (`(𝒢_ϑ,𝒩_ϑ)` is the gauge variation of
`(𝒢₋,𝒩₋)` by `ϑℳ₁`). Every clause of `IsPairS` is affine in the pair.
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Compare

open YMFlow

variable {N : ℕ}

/-! ## Linearity of the operations on kernels -/

theorem eval_comb {S S' : Type} (F₁ F₂ : TKer N S S') (a b t : ℝ) (s : S) (s' : S') :
    (a • F₁ + b • F₂).eval t s s' = a • F₁.eval t s s' + b • F₂.eval t s s' := by
  simp only [TKer.eval, Pi.add_apply, Pi.smul_apply, smul_add, Finset.smul_sum, Finset.sum_add_distrib]
  congr 1 <;> refine Finset.sum_congr rfl fun n _ => ?_ <;> rw [smul_comm]

private theorem tsum_comb {ι : Type} (A B : ι → LieEnd N) (a b : ℝ)
    (hA : ∀ β γ, Summable fun i => A i β γ) (hB : ∀ β γ, Summable fun i => B i β γ) :
    ∑' i, (a • A i + b • B i) = a • ∑' i, A i + b • ∑' i, B i := by
  have sA := YMFlow.Lib.Series.summableM hA
  have sB := YMFlow.Lib.Series.summableM hB
  rw [(sA.const_smul a).tsum_add (sB.const_smul b), sA.tsum_const_smul, sB.tsum_const_smul]

theorem mul_comb_left {S S' S'' : Type} (F₁ F₂ : TKer N S S') (G : TKer N S' S'') (a b : ℝ)
    (h₁ : F₁.MulSummable G) (h₂ : F₂.MulSummable G) :
    (a • F₁ + b • F₂).mul G = a • F₁.mul G + b • F₂.mul G := by
  funext n s s''
  simp only [TKer.mul, Pi.add_apply, Pi.smul_apply, Matrix.add_mul, Matrix.smul_mul]
  rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · exact tsum_comb _ _ a b (h₁ i j s s'') (h₂ i j s s'')
  · simp

theorem mul_comb_right {S S' S'' : Type} (F : TKer N S S') (G₁ G₂ : TKer N S' S'') (a b : ℝ)
    (h₁ : F.MulSummable G₁) (h₂ : F.MulSummable G₂) :
    F.mul (a • G₁ + b • G₂) = a • F.mul G₁ + b • F.mul G₂ := by
  funext n s s''
  simp only [TKer.mul, Pi.add_apply, Pi.smul_apply, Matrix.mul_add, Matrix.mul_smul]
  rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · exact tsum_comb _ _ a b (h₁ i j s s'') (h₂ i j s s'')
  · simp

theorem mulSummable_comb_left {S S' S'' : Type} {F₁ F₂ : TKer N S S'} {G : TKer N S' S''} (a b : ℝ)
    (h₁ : F₁.MulSummable G) (h₂ : F₂.MulSummable G) : (a • F₁ + b • F₂).MulSummable G := by
  intro i j s s'' α β
  simp only [Pi.add_apply, Pi.smul_apply, Matrix.add_mul, Matrix.smul_mul, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul]
  exact ((h₁ i j s s'' α β).mul_left a).add ((h₂ i j s s'' α β).mul_left b)

theorem mulSummable_comb_right {S S' S'' : Type} {F : TKer N S S'} {G₁ G₂ : TKer N S' S''} (a b : ℝ)
    (h₁ : F.MulSummable G₁) (h₂ : F.MulSummable G₂) : F.MulSummable (a • G₁ + b • G₂) := by
  intro i j s s'' α β
  simp only [Pi.add_apply, Pi.smul_apply, Matrix.mul_add, Matrix.mul_smul, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul]
  exact ((h₁ i j s s'' α β).mul_left a).add ((h₂ i j s s'' α β).mul_left b)

/-! ## The clauses of a pair are affine -/

theorem commMagneticBy_comb {S S' : Type} {X : Lie N} {L : Pt ℤ → Prop} {dS : SiteData S} {dS' : SiteData S'}
    {F₁ F₂ : TKer N S S'} (a b : ℝ) (h₁ : F₁.CommMagneticBy X L dS dS') (h₂ : F₂.CommMagneticBy X L dS dS') :
    (a • F₁ + b • F₂).CommMagneticBy X L dS dS' := by
  intro u hu n s s' α β
  have sm : ∀ F : TKer N S S', ContDiff ℝ 2 fun t =>
      (magPhase X t ((u 0 : ℝ) * dS.pos s 1) * F.eval t (dS.shift u s) (dS'.shift u s') *
        magPhase X t (-((u 0 : ℝ) * dS'.pos s' 1))) α β := fun F =>
    (((YMFlow.Lib.Torus.smM_magPhase X _).mul (YMFlow.Lib.Taylor.smM_eval F _ _)).mul
      (YMFlow.Lib.Torus.smM_magPhase X _)) α β
  have e : (fun t => (magPhase X t ((u 0 : ℝ) * dS.pos s 1) * (a • F₁ + b • F₂).eval t (dS.shift u s)
      (dS'.shift u s') * magPhase X t (-((u 0 : ℝ) * dS'.pos s' 1))) α β) = fun t =>
      a * (magPhase X t ((u 0 : ℝ) * dS.pos s 1) * F₁.eval t (dS.shift u s) (dS'.shift u s') *
        magPhase X t (-((u 0 : ℝ) * dS'.pos s' 1))) α β +
      b * (magPhase X t ((u 0 : ℝ) * dS.pos s 1) * F₂.eval t (dS.shift u s) (dS'.shift u s') *
        magPhase X t (-((u 0 : ℝ) * dS'.pos s' 1))) α β := by
    funext t
    rw [eval_comb]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul]
  have hn : (n : ℕ) ≤ 2 := Nat.lt_succ_iff.mp n.2
  rw [e, YMFlow.Lib.Taylor.taylorCoeff_add (contDiff_const.mul (sm F₁)) (contDiff_const.mul (sm F₂)) hn,
    YMFlow.Lib.Taylor.taylorCoeff_const_mul, YMFlow.Lib.Taylor.taylorCoeff_const_mul, h₁ u hu, h₂ u hu]
  simp only [Pi.add_apply, Pi.smul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]

theorem commColourX_comb {S S' : Type} {X : Lie N} {F₁ F₂ : TKer N S S'} (a b : ℝ)
    (h₁ : F₁.CommColourX X) (h₂ : F₂.CommColourX X) : (a • F₁ + b • F₂).CommColourX X := by
  intro n s s'
  simp only [Pi.add_apply, Pi.smul_apply, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    h₁ n s s', h₂ n s s']

theorem commInversion_comb {S S' : Type} {dS : SiteData S} {dS' : SiteData S'} {F₁ F₂ : TKer N S S'} (a b : ℝ)
    (h₁ : F₁.CommInversion dS dS') (h₂ : F₂.CommInversion dS dS') : (a • F₁ + b • F₂).CommInversion dS dS' := by
  intro n s s'
  simp only [Pi.add_apply, Pi.smul_apply, smul_add]
  rw [smul_comm _ a, smul_comm _ b, h₁ n s s', h₂ n s s']

private theorem rpow_le_of_le {B c d : ℝ} (hB : 1 ≤ B) (h : c ≤ d) : B ^ c ≤ B ^ d :=
  Real.rpow_le_rpow_of_exponent_le hB h

theorem polyGrowth_comb {S S' : Type} {dS : SiteData S} {dS' : SiteData S'} {F₁ F₂ : TKer N S S'} (a b : ℝ)
    (h₁ : F₁.PolyGrowth dS dS') (h₂ : F₂.PolyGrowth dS dS') : (a • F₁ + b • F₂).PolyGrowth dS dS' := by
  obtain ⟨C₁, hC₁⟩ := h₁
  obtain ⟨C₂, hC₂⟩ := h₂
  refine ⟨max (max C₁ C₂) (|a| * |C₁| + |b| * |C₂|), fun n s s' α β => ?_⟩
  set B := 1 + enorm4 (dS.pos s) + enorm4 (dS'.pos s')
  have hB : 1 ≤ B := by
    have := Real.sqrt_nonneg (esq (dS.pos s)); have := Real.sqrt_nonneg (esq (dS'.pos s'))
    simp only [B, enorm4]; linarith
  set M := max (max C₁ C₂) (|a| * |C₁| + |b| * |C₂|)
  have hp : 0 ≤ B ^ M := Real.rpow_nonneg (by linarith) _
  have e1 : |F₁ n s s' α β| ≤ |C₁| * B ^ M :=
    (hC₁ n s s' α β).trans (mul_le_mul (le_abs_self _) (rpow_le_of_le hB ((le_max_left _ _).trans
      (le_max_left _ _))) (Real.rpow_nonneg (by linarith) _) (abs_nonneg _))
  have e2 : |F₂ n s s' α β| ≤ |C₂| * B ^ M :=
    (hC₂ n s s' α β).trans (mul_le_mul (le_abs_self _) (rpow_le_of_le hB ((le_max_right _ _).trans
      (le_max_left _ _))) (Real.rpow_nonneg (by linarith) _) (abs_nonneg _))
  simp only [Pi.add_apply, Pi.smul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  calc |a * F₁ n s s' α β + b * F₂ n s s' α β|
      ≤ |a| * |F₁ n s s' α β| + |b| * |F₂ n s s' α β| := by
        rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
    _ ≤ |a| * (|C₁| * B ^ M) + |b| * (|C₂| * B ^ M) := by gcongr
    _ = (|a| * |C₁| + |b| * |C₂|) * B ^ M := by ring
    _ ≤ M * B ^ M := mul_le_mul_of_nonneg_right (le_max_right _ _) hp

/-- **A convex (affine) combination of two pairs is a pair** (B:549, "since (e.pair) is affine"). -/
theorem isPairS_comb {F Gp : Type} [DecidableEq F] {X : Lie N} {L : Pt ℤ → Prop} {dF : SiteData F}
    {dG : SiteData Gp} {Kk : TKer N F F} {D : TKer N F Gp} {Ig : TKer N Gp Gp} {G₁ G₂ : TKer N F F}
    {N₁ N₂ : TKer N Gp F} (a b : ℝ) (hab : a + b = 1) (h₁ : IsPairS X L dF dG Kk D Ig G₁ N₁)
    (h₂ : IsPairS X L dF dG Kk D Ig G₂ N₂) :
    IsPairS X L dF dG Kk D Ig (a • G₁ + b • G₂) (a • N₁ + b • N₂) := by
  obtain ⟨s₁, m₁, c₁, i₁, p₁, nm₁, nc₁, ni₁, np₁, gk₁, dn₁, nd₁, in₁, e₁, f₁, g₁⟩ := h₁
  obtain ⟨s₂, m₂, c₂, i₂, p₂, nm₂, nc₂, ni₂, np₂, gk₂, dn₂, nd₂, in₂, e₂, f₂, g₂⟩ := h₂
  refine ⟨fun n e e' => ?_, commMagneticBy_comb a b m₁ m₂, commColourX_comb a b c₁ c₂,
    commInversion_comb a b i₁ i₂, polyGrowth_comb a b p₁ p₂, commMagneticBy_comb a b nm₁ nm₂,
    commColourX_comb a b nc₁ nc₂, commInversion_comb a b ni₁ ni₂, polyGrowth_comb a b np₁ np₂,
    mulSummable_comb_left a b gk₁ gk₂, mulSummable_comb_right a b dn₁ dn₂,
    mulSummable_comb_left a b nd₁ nd₂, mulSummable_comb_right a b in₁ in₂, ?_, ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, Matrix.transpose_add, Matrix.transpose_smul, s₁ n e e', s₂ n e e']
  · rw [mul_comb_left _ _ _ a b gk₁ gk₂, mul_comb_right _ _ _ a b dn₁ dn₂]
    calc a • G₁.mul Kk + b • G₂.mul Kk + (a • D.mul N₁ + b • D.mul N₂)
        = a • (G₁.mul Kk + D.mul N₁) + b • (G₂.mul Kk + D.mul N₂) := by
          simp only [smul_add]; abel
      _ = TKer.one := by rw [e₁, e₂, ← add_smul, hab, one_smul]
  · rw [mul_comb_left _ _ _ a b nd₁ nd₂, f₁, f₂, ← add_smul, hab, one_smul]
  · rw [mul_comb_right _ _ _ a b in₁ in₂, g₁, g₂]

/-! ## Scalar multiples -/

theorem mul_smul_left {S S' S'' : Type} (c : ℝ) (F : TKer N S S') (G : TKer N S' S'') :
    (c • F).mul G = c • F.mul G := by
  funext n s s''
  simp only [TKer.mul, Pi.smul_apply, Matrix.smul_mul, tsum_const_smul'', Finset.smul_sum, smul_ite, smul_zero]

theorem adj_smul {S S' : Type} (c : ℝ) (F : TKer N S S') : (c • F).adj = c • F.adj := by
  funext n s' s
  simp only [TKer.adj, Pi.smul_apply, Matrix.transpose_smul]

theorem pairSymm_smul {S S' : Type} {X : Lie N} {dS : SiteData S} {dS' : SiteData S'} {M : TKer N S S'} (c : ℝ)
    (h : M.PairSymm X dS dS') : (c • M).PairSymm X dS dS' := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have e : c • M = c • M + (0 : ℝ) • M := by rw [zero_smul, add_zero]
  rw [e]
  exact ⟨commMagneticBy_comb c 0 h1 h1, commColourX_comb c 0 h2 h2, commInversion_comb c 0 h3 h3,
    polyGrowth_comb c 0 h4 h4⟩

/-- **`(𝒢_ϑ,𝒩_ϑ)` is the gauge variation of `(𝒢₋,𝒩₋)` by `ϑℳ`** (B:722, Step 1), when `(𝒢₊,𝒩₊)` is that of
`(𝒢₋,𝒩₋)` by `ℳ`. -/
theorem comb_eq_var {F P : Type} {D : TKer N F P} {Kk : TKer N F F} {Gm Gp : TKer N F F} {Nm Np : TKer N P F}
    {M : TKer N P F} (hG : Gp - Gm = -(D.mul M) - M.adj.mul D.adj) (hN : Np - Nm = M.mul Kk) (ϑ : ℝ) :
    (1 - ϑ) • Gm + ϑ • Gp = Gm - D.mul (ϑ • M) - (ϑ • M).adj.mul D.adj ∧
      (1 - ϑ) • Nm + ϑ • Np = Nm + (ϑ • M).mul Kk := by
  rw [Lib.Resolvent.mul_smul_right, adj_smul, mul_smul_left, mul_smul_left]
  have eG : Gp = Gm + (-(D.mul M) - M.adj.mul D.adj) := by rw [← hG]; abel
  have eN : Np = Nm + M.mul Kk := by rw [← hN]; abel
  rw [eG, eN]
  constructor
  · simp only [smul_add, smul_sub, smul_neg, sub_smul, one_smul]; abel
  · simp only [smul_add, sub_smul, one_smul]; abel

end YMFlow.M3.Proofs.Compare
