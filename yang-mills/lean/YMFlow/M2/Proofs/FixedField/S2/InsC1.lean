module

public import YMFlow.M2.Proofs.FixedField.S2.AddCoord
public import YMFlow.Lib.Taylor.Taylor28

/-!
# l.fixedfield, helper: `Σ_j ins(𝒞(p,j)) ins(𝒞⁻¹(j,p')) = δ` (x.taylorrules (c))

For a critical family on `ℤ⁴`, x.taylorrules (c) applies to `F_j(B) = 𝒞(e^B)(p,j)`, `G_j(B) = 𝒞⁻¹(e^B)(j,p')`
(`ins_cinv_sum`): the hypotheses are the bounds of x.critcoeff at `V₀ = e^{B₀}` in additive coordinates
(`coeffBound_add`), at most `|FreeIdx|` free links per coarse cell (`FreeIx`), and `Σ_j F_jG_j = δ_{pp'}` near `0`
(`IsInvExpZ`), whose insertion is `δ_{n0}δ_{pp'}` (`taylorInsert_of_const`).
-/

@[expose] public section

noncomputable section

open scoped Topology
open Filter Set

open YMFlow.Lib.SUChart (absSU_expSU_le)
open YMFlow.Lib.Taylor (expMul_one_apply norm_magA1_le_CriticalField)

namespace YMFlow.M2.Proofs.FixedField.S2

open YMFlow

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

/-- An indexing of the free links of `ℤ⁴` by pairs (coarse point, free cell coordinate). -/
structure FreeIx (b N : ℕ) where
  /-- The bijection. -/
  e : Pt ℤ × FreeIdx b N ≃ FreeLinkZ b N
  /-- It is `(y, a) ↦ (a.link y, α)`. -/
  link : ∀ y a, (e (y, a)).1 = (a.1.link y, a.1.2.2)
  /-- The coarse cell of `a.link y` is `y`. -/
  cell : ∀ y a, cellZ b (e (y, a)).1.1.1 = y

theorem coeffBound_mono {G : Field ℤ (Lie N) → ℝ} {B₀ : Field ℤ (Lie N)} {m n : ℕ} {xs : Fin m → Pt ℤ}
    {c C c' C' : ℝ} (h : CoeffBound G B₀ xs n c C) (hc : c' ≤ c) (hC : C ≤ C') (hC' : 0 ≤ C') :
    CoeffBound G B₀ xs n c' C' := by
  refine ⟨h.1, fun fs Ys => (h.2 fs Ys).trans ?_⟩
  have hD : (0 : ℝ) ≤ (ptDiam (Fin.append xs fun i => (fs i).1) : ℝ) := Nat.cast_nonneg _
  have he : Real.exp (-(c * ptDiam (Fin.append xs fun i => (fs i).1))) ≤
      Real.exp (-(c' * ptDiam (Fin.append xs fun i => (fs i).1))) :=
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hc hD))
  have hP : 0 ≤ ∏ i, ‖Ys i‖ := Finset.prod_nonneg fun i _ => norm_nonneg _
  calc C * Real.exp (-(c * ptDiam (Fin.append xs fun i => (fs i).1))) * ∏ i, ‖Ys i‖
      ≤ C' * Real.exp (-(c * ptDiam (Fin.append xs fun i => (fs i).1))) * ∏ i, ‖Ys i‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le) hP
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hC') hP

theorem boundZ_mono {K : Construction N ε} {W0 : LocalAction N c Cj} {r r' : ℝ} {n : ℕ} {c₁ C₁ c₂ C₂ : ℝ}
    (h : CritCoeff.BoundZ K W0 r r' n c₁ C₁) (hc : c₂ ≤ c₁) (hC : C₁ ≤ C₂) (hC₂ : 0 ≤ C₂) :
    CritCoeff.BoundZ K W0 r r' n c₂ C₂ := by
  intro Ustar Cst Lst hfam V₀ hV₀
  obtain ⟨h1, h2⟩ := h Ustar Cst Lst hfam V₀ hV₀
  refine ⟨fun e α => coeffBound_mono (h1 e α) hc hC hC₂, fun p p' => ?_⟩
  exact ⟨coeffBound_mono (h2 p p').1 hc hC hC₂, coeffBound_mono (h2 p p').2.1 hc hC hC₂,
    coeffBound_mono (h2 p p').2.2 hc hC hC₂⟩

/-- One pair of constants for all orders `≤ n`. -/
theorem boundZ_upto {K : Construction N ε} {W0 : LocalAction N c Cj} {r r' : ℝ}
    (hBZ : ∀ n : ℕ, ∃ c₁ C₁ : ℝ, 0 < c₁ ∧ CritCoeff.BoundZ K W0 r r' n c₁ C₁) (n : ℕ) :
    ∃ c₁ C₁ : ℝ, 0 < c₁ ∧ 0 ≤ C₁ ∧ ∀ m ≤ n, CritCoeff.BoundZ K W0 r r' m c₁ C₁ := by
  induction n with
  | zero =>
    obtain ⟨c₁, C₁, hc₁, h⟩ := hBZ 0
    refine ⟨c₁, |C₁|, hc₁, abs_nonneg _, fun m hm => ?_⟩
    obtain rfl : m = 0 := by omega
    exact boundZ_mono h le_rfl (le_abs_self _) (abs_nonneg _)
  | succ n ih =>
    obtain ⟨c, C, hc, hC, h⟩ := ih
    obtain ⟨c₁, C₁, hc₁, h1⟩ := hBZ (n + 1)
    refine ⟨min c c₁, max C |C₁|, lt_min hc hc₁, le_max_of_le_left hC, fun m hm => ?_⟩
    rcases Nat.lt_or_ge m (n + 1) with hlt | hge
    · exact boundZ_mono (h m (by omega)) (min_le_left _ _) (le_max_left _ _) (le_max_of_le_left hC)
    · obtain rfl : m = n + 1 := by omega
      exact boundZ_mono h1 (min_le_right _ _) ((le_abs_self _).trans (le_max_right _ _))
        (le_max_of_le_left hC)

theorem coarseChart_one (G : Field ℤ (SU N) → ℝ) : coarseChart G 1 = fun B => G (expField B) := by
  funext B
  simp only [coarseChart]
  congr 1
  funext e
  rw [expMul_one_apply]
  rfl

/-- **The bounds of x.taylorrules (c)** for `𝒞` and `𝒞⁻¹`, from x.critcoeff. -/
theorem add_bounds {K : Construction N ε} {W0 : LocalAction N c Cj} {r r' : ℝ} (hr' : 0 < r')
    (hBZ : ∀ n : ℕ, ∃ c₁ C₁ : ℝ, 0 < c₁ ∧ CritCoeff.BoundZ K W0 r r' n c₁ C₁)
    {Ustar : Field ℤ (SU N) → Field ℤ (SU N)} {Cst Lst : Field ℤ (SU N) → FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ}
    (hfam : IsCritFamZ K W0 r r' Ustar Cst Lst) (n : ℕ) :
    ∃ c C δ : ℝ, 0 < c ∧ 0 < δ ∧ ∀ B₀ : Field ℤ (Lie N), (∀ e, ‖B₀ e‖ ≤ δ) → ∀ p p' : FreeLinkZ K.b N,
      CoeffBound (coarseChart (fun V => Cst V p p') 1) B₀ ![cellZ K.b p.1.1.1, cellZ K.b p'.1.1.1] n c C ∧
      CoeffBound (coarseChart (fun V => critHessZ K W0 V (Ustar V) p p') 1) B₀
        ![cellZ K.b p.1.1.1, cellZ K.b p'.1.1.1] n c C := by
  have hN : 0 < N := lt_of_lt_of_le (by norm_num) K.two_le_N
  obtain ⟨c₁, C₁, hc₁, hC₁, hB⟩ := boundZ_upto hBZ n
  obtain ⟨δ, C', hδ, hadd⟩ := coeffBound_add (N := N) n (half_pos hr') hc₁.le hC₁
  have hV : ∀ B₀ : Field ℤ (Lie N), (∀ e, ‖B₀ e‖ ≤ r' / 2) → ∀ f, absSU (expField B₀ f) < r' := fun B₀ hB₀ f =>
    (absSU_expSU_le hN (B₀ f)).trans_lt ((hB₀ f).trans_lt (half_lt_self hr'))
  refine ⟨c₁, C', δ, hc₁, hδ, fun B₀ hB₀ p p' => ⟨?_, ?_⟩⟩
  · rw [coarseChart_one]
    exact hadd (fun V => Cst V p p') 2 _
      (fun B₁ hB₁ j hj => ((hB j hj Ustar Cst Lst hfam (expField B₁) (hV B₁ hB₁)).2 p p').2.1) B₀ hB₀
  · rw [coarseChart_one]
    exact hadd (fun V => critHessZ K W0 V (Ustar V) p p') 2 _
      (fun B₁ hB₁ j hj => ((hB j hj Ustar Cst Lst hfam (expField B₁) (hV B₁ hB₁)).2 p p').1) B₀ hB₀

/-- **The insertion into a function constant near `0`.** -/
theorem taylorInsert_of_const {G : Field ℤ (Lie N) → ℝ} {a δ : ℝ} (hδ : 0 < δ)
    (hG : ∀ B : Field ℤ (Lie N), (∀ e, ‖B e‖ ≤ δ) → G B = a) (A : Field ℤ (Lie N)) (n : ℕ) :
    taylorInsert G A n = if n = 0 then a else 0 := by
  have hd : ∀ (fs : Fin n → Link ℤ) (Ys : Fin n → Lie N), dirDeriv G 0 fs Ys = if n = 0 then a else 0 := by
    intro fs Ys
    set S : ℝ := ∑ i, ‖Ys i‖ + 1
    have hS : 0 < S := by positivity
    have hev : (fun t : Fin n → ℝ => G (0 + ∑ i, t i • atLink (fs i) (Ys i))) =ᶠ[𝓝 0] fun _ => a := by
      filter_upwards [Metric.ball_mem_nhds (0 : Fin n → ℝ) (div_pos hδ hS)] with t ht
      refine hG _ fun e => ?_
      rw [zero_add]
      refine (YMFlow.Lib.Taylor.norm_sum_atLink_le fs Ys t e).trans ?_
      rw [Metric.mem_ball, dist_zero_right] at ht
      have h1 : ‖t‖ * ∑ i, ‖Ys i‖ ≤ ‖t‖ * S :=
        mul_le_mul_of_nonneg_left (by simp only [S]; linarith) (norm_nonneg _)
      have h2 : ‖t‖ * S ≤ δ := by rw [lt_div_iff₀ hS] at ht; exact ht.le
      linarith
    unfold dirDeriv
    rw [(hev.iteratedFDeriv ℝ n).eq_of_nhds]
    split_ifs with hn
    · subst hn
      simp
    · rw [iteratedFDeriv_const_of_ne hn]
      rfl
  unfold taylorInsert
  simp only [hd]
  split_ifs with hn
  · subst hn
    simp
  · simp

/-- **x.taylorrules (c) for `𝒞·𝒞⁻¹`.** -/
theorem ins_cinv_sum {K : Construction N ε} {W0 : LocalAction N c Cj} {r r' : ℝ} (hr' : 0 < r')
    (hTC : TaylorRules.PartC N) (FI : FreeIx K.b N)
    (hBZ : ∀ n : ℕ, ∃ c₁ C₁ : ℝ, 0 < c₁ ∧ CritCoeff.BoundZ K W0 r r' n c₁ C₁)
    {Ustar : Field ℤ (SU N) → Field ℤ (SU N)} {Cst Lst : Field ℤ (SU N) → FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ}
    (hfam : IsCritFamZ K W0 r r' Ustar Cst Lst) (X : Lie N) (hX : ‖X‖ = 1) (p p' : FreeLinkZ K.b N) (n : ℕ) :
    Summable (fun j : FreeLinkZ K.b N => ∑ k ∈ Finset.range (n + 1),
      |taylorInsert (coarseChart (fun V => Cst V p j) 1) (magA1 X) k *
        taylorInsert (coarseChart (fun V => critHessZ K W0 V (Ustar V) j p') 1) (magA1 X) (n - k)|) ∧
    ∑' j : FreeLinkZ K.b N, ∑ k ∈ Finset.range (n + 1),
      taylorInsert (coarseChart (fun V => Cst V p j) 1) (magA1 X) k *
        taylorInsert (coarseChart (fun V => critHessZ K W0 V (Ustar V) j p') 1) (magA1 X) (n - k) =
      if n = 0 ∧ p = p' then 1 else 0 := by
  have hN : 0 < N := lt_of_lt_of_le (by norm_num) K.two_le_N
  have hmult : ∃ M : ℕ, ∀ x, {j : FreeLinkZ K.b N | cellZ K.b j.1.1.1 = x}.Finite ∧
      {j : FreeLinkZ K.b N | cellZ K.b j.1.1.1 = x}.ncard ≤ M := by
    refine ⟨Fintype.card (FreeIdx K.b N), fun x => ?_⟩
    have hs : {j : FreeLinkZ K.b N | cellZ K.b j.1.1.1 = x} = (fun a => FI.e (x, a)) '' Set.univ := by
      ext j
      simp only [Set.mem_setOf_eq, Set.image_univ, Set.mem_range]
      constructor
      · intro hj
        refine ⟨(FI.e.symm j).2, ?_⟩
        have h1 : FI.e (FI.e.symm j) = j := FI.e.apply_symm_apply j
        have h2 := FI.cell (FI.e.symm j).1 (FI.e.symm j).2
        rw [Prod.mk.eta, h1, hj] at h2
        conv_rhs => rw [← h1]
        rw [← Prod.mk.eta (p := FI.e.symm j), h2]
      · rintro ⟨a, rfl⟩
        exact FI.cell x a
    rw [hs]
    refine ⟨Set.toFinite _, (Set.ncard_image_le (Set.toFinite _)).trans ?_⟩
    rw [Set.ncard_univ, Nat.card_eq_fintype_card]
  have hbd : ∀ n, ∃ c C δ : ℝ, 0 < c ∧ 0 < δ ∧ ∀ B₀ : Field ℤ (Lie N), (∀ e, ‖B₀ e‖ ≤ δ) →
      ∀ j : FreeLinkZ K.b N,
        CoeffBound (coarseChart (fun V => Cst V p j) 1) B₀ ![cellZ K.b p.1.1.1, cellZ K.b j.1.1.1] n c C ∧
        CoeffBound (coarseChart (fun V => critHessZ K W0 V (Ustar V) j p') 1) B₀
          ![cellZ K.b j.1.1.1, cellZ K.b p'.1.1.1] n c C := by
    intro n
    obtain ⟨c, C, δ, hc, hδ, h⟩ := add_bounds hr' hBZ hfam n
    exact ⟨c, C, δ, hc, hδ, fun B₀ hB₀ j => ⟨(h B₀ hB₀ p j).1, (h B₀ hB₀ j p').2⟩⟩
  obtain ⟨-, -, hins⟩ := hTC (FreeLinkZ K.b N) (fun j => cellZ K.b j.1.1.1) hmult
    (fun j => coarseChart (fun V => Cst V p j) 1)
    (fun j => coarseChart (fun V => critHessZ K W0 V (Ustar V) j p') 1)
    (cellZ K.b p.1.1.1) (cellZ K.b p'.1.1.1) hbd
  obtain ⟨hsum, heq⟩ := hins (magA1 X) ⟨1, 1, norm_magA1_le_CriticalField X hX⟩ n
  refine ⟨hsum, ?_⟩
  rw [← heq]
  have hconst : ∀ B : Field ℤ (Lie N), (∀ e, ‖B e‖ ≤ r') →
      (∑' j : FreeLinkZ K.b N, coarseChart (fun V => Cst V p j) 1 B *
        coarseChart (fun V => critHessZ K W0 V (Ustar V) j p') 1 B) = if p = p' then 1 else 0 := by
    intro B hB
    have hV : ∀ f, absSU (expField B f) ≤ r' := fun f => (absSU_expSU_le hN (B f)).trans (hB f)
    have hinv := ((hfam (expField B) hV).1.2.2).2.2.2.2 p p'
    simp only [coarseChart_one]
    apply Complex.ofReal_injective
    rw [Complex.ofReal_tsum]
    simp only [Complex.ofReal_mul]
    rw [hinv]
    split_ifs <;> simp
  rw [taylorInsert_of_const hr' hconst]
  by_cases hn : n = 0
  · subst hn; simp
  · simp [hn]

end YMFlow.M2.Proofs.FixedField.S2
