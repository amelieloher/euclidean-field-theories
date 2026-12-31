module

public import YMFlow.M2.Proofs.FixedField.S2.InsC1
public import YMFlow.Lib.Taylor.Taylor41

/-!
# l.fixedfield, helper: the insertion into `G(U_*(e^B), e^B, 𝒞(e^B))` for a local `G`

x.taylorrules (b) for the components `⟨u_α, log U_*(e^B)_l⟩` (`l ∈ S`), `⟨u_α, B_f⟩` (`f ∈ S'`) and finitely many entries
`𝒞(e^B)(p, p')`, and `Ψ = G` in these coordinates (smooth at the value at `B = 0`): the insertion of `A^{(1)}` into
`B ↦ G(U_*(e^B), e^B, 𝒞(e^B))` is the Taylor coefficient of `t ↦ G(Ũ^{(t)}, U^{(t)}, Σ_k t^k ins_k(𝒞))` (`ins_GC`), the
insertions of `log U_*` and `B` being `tÃ^{(1)}` and `tA^{(1)}` (l.criticalfield (iii), `taylorInsert_cf`).
-/

@[expose] public section

noncomputable section

open scoped Topology
open Filter Set

open YMFlow.Lib.Misc (ptDiam_anchor_le)
open YMFlow.Lib.SUChart (exists_absSU_expSU_lt expSU_zero' logSU_one)
open YMFlow.Lib.Taylor (Gα aT abs_one_lt cf clause_one decay_cf expMul_one_apply jet_hyps magField_eq_expMul
  magTildeA1_eq magTilde_eq norm_magA1_le_CriticalField sum_basis_smul sum_pow_ite taylorInsert_cf
  taylorInsert_congr_small)

namespace YMFlow.M2.Proofs.FixedField.S3

open YMFlow S2

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

/-- An entry of `𝒞(e^B)` has decaying coefficients around the cell of its first index. -/
theorem decay_cst {K : Construction N ε} {W0 : LocalAction N c Cj} {r r' : ℝ} (hr' : 0 < r')
    (hBZ : ∀ n : ℕ, ∃ c₁ C₁ : ℝ, 0 < c₁ ∧ CritCoeff.BoundZ K W0 r r' n c₁ C₁)
    {Ustar : Field ℤ (SU N) → Field ℤ (SU N)} {Cst Lst : Field ℤ (SU N) → FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ}
    (hfam : IsCritFamZ K W0 r r' Ustar Cst Lst) (p p' : FreeLinkZ K.b N) :
    HasDecayCoeffs (coarseChart (fun V => Cst V p p') 1) (cellZ K.b p.1.1.1) := by
  intro n
  obtain ⟨c₁, C₁, hc₁, hB⟩ := hBZ n
  have h := ((hB Ustar Cst Lst hfam 1 (abs_one_lt K hr')).2 p p').2.1
  refine ⟨c₁, |C₁|, hc₁, h.1, fun fs Ys => (h.2 fs Ys).trans ?_⟩
  have hD := ptDiam_anchor_le (cellZ K.b p.1.1.1) (cellZ K.b p'.1.1.1) fun i => (fs i).1
  have hD' : (ptDiam (Fin.append ![cellZ K.b p.1.1.1] fun i => (fs i).1) : ℝ) ≤
      ptDiam (Fin.append ![cellZ K.b p.1.1.1, cellZ K.b p'.1.1.1] fun i => (fs i).1) := by exact_mod_cast hD
  have hP : 0 ≤ ∏ i, ‖Ys i‖ := Finset.prod_nonneg fun i _ => norm_nonneg _
  refine mul_le_mul_of_nonneg_right (mul_le_mul (le_abs_self _) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
    (abs_nonneg _)) hP
  exact neg_le_neg (mul_le_mul_of_nonneg_left hD' hc₁.le)

/-- **The insertion into `G(U_*, ·, 𝒞)`.** -/
theorem ins_GC {K : Construction N ε} (hI : M2.Image.Stmt N ε K) (hTR : TaylorRules.Stmt N)
    {W0 : LocalAction N c Cj} {r r' : ℝ}
    (hr : 0 < r) (hr' : 0 < r') (hexp : ∀ V : SU N, absSU V ≤ r / 2 → expSU (logSU V) = V)
    (hF : CritField.Body K W0 r r') (hB : CritCoeff.Body K W0 r r') (X : Lie N) (hX : ‖X‖ = 1)
    {Ustar : Field ℤ (SU N) → Field ℤ (SU N)} {Cst Lst : Field ℤ (SU N) → FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ}
    (hfam : IsCritFamZ K W0 r r' Ustar Cst Lst)
    {P : Type} [Fintype P] (π : P → FreeLinkZ K.b N × FreeLinkZ K.b N)
    (S S' : Finset (Link ℤ)) (G : Field ℤ (SU N) → Field ℤ (SU N) → (P → ℝ) → ℝ)
    (hloc : ∀ U U' V V' x, (∀ e ∈ S, U e = U' e) → (∀ f ∈ S', V f = V' f) → G U V x = G U' V' x)
    (hsm : ∀ j : ℕ, ContDiffAt ℝ j
      (fun abx : ((S → Lie N) × (S' → Lie N)) × (P → ℝ) =>
        G (expMul (extendZero S abx.1.1) 1) (expMul (extendZero S' abx.1.2) 1) abx.2)
      ((0 : (S → Lie N) × (S' → Lie N)), fun p => Cst 1 (π p).1 (π p).2)) (n : ℕ) :
    taylorInsert (coarseChart (fun V => G (Ustar V) V (fun p => Cst V (π p).1 (π p).2)) 1) (magA1 X) n =
      taylorCoeff n fun t => G (magTilde K.b X t) (magField X t) (fun p =>
        ∑ k ∈ Finset.range (n + 1), t ^ k * taylorInsert (coarseChart (fun V => Cst V (π p).1 (π p).2) 1) (magA1 X) k) := by
  have hN : 0 < N := lt_of_lt_of_le (by norm_num) K.two_le_N
  obtain ⟨⟨Lg, hC⟩, hD, hinv, c₁, C₁, hc₁, hH⟩ := jet_hyps hI hr hr' hexp hF hB X hX hfam
  have hBZ : ∀ n : ℕ, ∃ c₁ C₁ : ℝ, 0 < c₁ ∧ CritCoeff.BoundZ K W0 r r' n c₁ C₁ := fun n => by
    obtain ⟨c₁, C₁, hc₁, h, -⟩ := hB.2.1 n
    exact ⟨c₁, C₁, hc₁, h⟩
  -- the components
  let ι := ((S × LieIdx N) ⊕ (S' × LieIdx N)) ⊕ P
  let eq := Fintype.equivFin ι
  let Fι : ι → Field ℤ (Lie N) → ℝ := Sum.elim (Sum.elim (fun p => Gα Ustar p.1.1 p.2) (fun p => cf p.1.1 p.2))
    (fun p => coarseChart (fun V => Cst V (π p).1 (π p).2) 1)
  let xι : ι → Pt ℤ := Sum.elim (Sum.elim (fun p => cellZ K.b p.1.1.1) (fun p => p.1.1.1))
    (fun p => cellZ K.b (π p).1.1.1.1)
  let F : Fin (Fintype.card ι) → Field ℤ (Lie N) → ℝ := fun i => Fι (eq.symm i)
  have hFe : ∀ x : ι, F (eq x) = Fι x := fun x => by simp [F]
  have hdec : ∀ i, HasDecayCoeffs (F i) (xι (eq.symm i)) := by
    intro i
    rcases hi : eq.symm i with (⟨⟨e, he⟩, α⟩ | ⟨⟨f, hf⟩, α⟩) | p
    · intro k
      obtain ⟨c₂, C₂, hc₂, h⟩ := hD k
      refine ⟨c₂, C₂, hc₂, ?_⟩
      simp only [F, hi, Fι, xι, Sum.elim_inl]
      exact h e α
    · simp only [F, hi, Fι, xι, Sum.elim_inl, Sum.elim_inr]
      exact decay_cf f α
    · simp only [F, hi, Fι, xι, Sum.elim_inr]
      exact decay_cst hr' hBZ hfam (π p).1 (π p).2
  let aS : (Fin (Fintype.card ι) → ℝ) → (S → Lie N) := fun y e =>
    ∑ α, y (eq (Sum.inl (Sum.inl (e, α)))) • lieBasis N α
  let bS : (Fin (Fintype.card ι) → ℝ) → (S' → Lie N) := fun y f =>
    ∑ α, y (eq (Sum.inl (Sum.inr (f, α)))) • lieBasis N α
  let cS : (Fin (Fintype.card ι) → ℝ) → (P → ℝ) := fun y p => y (eq (Sum.inr p))
  let Ψ : (Fin (Fintype.card ι) → ℝ) → ℝ := fun y =>
    G (expMul (extendZero S (aS y)) 1) (expMul (extendZero S' (bS y)) 1) (cS y)
  have hlin : ContDiff ℝ ⊤ (fun y : Fin (Fintype.card ι) → ℝ => ((aS y, bS y), cS y)) := by
    refine ContDiff.prodMk (ContDiff.prodMk ?_ ?_) ?_
    · exact contDiff_pi.2 fun e => ContDiff.sum fun α _ => (contDiff_apply ℝ ℝ _).smul contDiff_const
    · exact contDiff_pi.2 fun f => ContDiff.sum fun α _ => (contDiff_apply ℝ ℝ _).smul contDiff_const
    · exact contDiff_pi.2 fun p => contDiff_apply ℝ ℝ _
  have hlin0 : ((aS fun i => F i 0, bS fun i => F i 0), cS fun i => F i 0) =
      (((0 : (S → Lie N) × (S' → Lie N))), fun p => Cst 1 (π p).1 (π p).2) := by
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · funext e
      simp only [aS, hFe, Fι, Sum.elim_inl, Gα, coarseChart, Prod.fst_zero, Pi.zero_apply]
      refine Finset.sum_eq_zero fun α _ => ?_
      have h1 : expMul (0 : Field ℤ (Lie N)) 1 = 1 := by funext l; simp [expMul, expSU_zero']
      rw [h1, hC.one]
      simp [logSU_one]
    · funext f
      simp only [bS, hFe, Fι, Sum.elim_inl, Sum.elim_inr, cf, Prod.snd_zero, Pi.zero_apply]
      simp
    · funext p
      simp only [cS, hFe, Fι, Sum.elim_inr, coarseChart]
      congr 1
      funext l; simp [expMul, expSU_zero']
  have hΨ : ∀ j : ℕ, ContDiffAt ℝ j Ψ fun i => F i 0 := by
    intro j
    have h := hsm j
    rw [← hlin0] at h
    exact ContDiffAt.comp (g := fun abx : ((S → Lie N) × (S' → Lie N)) × (P → ℝ) =>
        G (expMul (extendZero S abx.1.1) 1) (expMul (extendZero S' abx.1.2) 1) abx.2)
      (f := fun y : Fin (Fintype.card ι) → ℝ => ((aS y, bS y), cS y)) _ h
      (hlin.of_le le_top).contDiffAt
  have hgrow : GrowsPoly (magA1 X) := ⟨1, 1, norm_magA1_le_CriticalField X hX⟩
  obtain ⟨-, hPB⟩ := hTR.2.1 (Fintype.card ι) F (fun i => xι (eq.symm i)) hdec Ψ hΨ (magA1 X) hgrow n
  -- the left side
  obtain ⟨η, hη, hηA⟩ := exists_absSU_expSU_lt hN hr'
  have hL : taylorInsert (coarseChart (fun V => G (Ustar V) V (fun p => Cst V (π p).1 (π p).2)) 1) (magA1 X) n =
      taylorInsert (fun B => Ψ fun i => F i B) (magA1 X) n := by
    refine taylorInsert_congr_small hη (fun B hB => ?_) _ n
    have hV : ∀ f, absSU (expMul B 1 f) ≤ r' := fun f => by
      rw [expMul_one_apply]; exact (hηA _ (hB f)).le
    simp only [coarseChart, Ψ]
    have hx : (fun p => Cst (expMul B 1) (π p).1 (π p).2) = cS fun i => F i B := by
      funext p
      simp only [cS, hFe, Fι, Sum.elim_inr, coarseChart]
    rw [hx]
    refine hloc _ _ _ _ _ (fun e he => ?_) (fun f hf => ?_)
    · rw [expMul_one_apply]
      simp only [extendZero, dif_pos he, aS, hFe, Fι, Sum.elim_inl, Gα, coarseChart]
      rw [(lieBasis N).sum_repr', hexp _ (hC.small _ hV e)]
    · rw [expMul_one_apply, expMul_one_apply]
      simp only [extendZero, dif_pos hf, bS, hFe, Fι, Sum.elim_inl, Sum.elim_inr, cf]
      rw [(lieBasis N).sum_repr']
  rw [hL, hPB]
  -- the right side
  set s : ℝ → ℝ := fun t => if 1 ≤ n then t else 0 with hs
  have hpt : ∀ t : ℝ, (Ψ fun i => ∑ k ∈ Finset.range (n + 1), t ^ k * taylorInsert (F i) (magA1 X) k) =
      G (magTilde K.b X (s t)) (magField X (s t)) (fun p => ∑ k ∈ Finset.range (n + 1),
        t ^ k * taylorInsert (coarseChart (fun V => Cst V (π p).1 (π p).2) 1) (magA1 X) k) := by
    intro t
    simp only [Ψ]
    have hx : (cS fun i => ∑ k ∈ Finset.range (n + 1), t ^ k * taylorInsert (F i) (magA1 X) k) =
        fun p => ∑ k ∈ Finset.range (n + 1),
          t ^ k * taylorInsert (coarseChart (fun V => Cst V (π p).1 (π p).2) 1) (magA1 X) k := by
      funext p
      simp only [cS, hFe, Fι, Sum.elim_inr]
    rw [hx]
    refine hloc _ _ _ _ _ (fun e he => ?_) (fun f hf => ?_)
    · rw [expMul_one_apply, magTilde_eq, expMul_one_apply]
      simp only [extendZero, dif_pos he, aS, hFe, Fι, Sum.elim_inl]
      congr 1
      refine sum_basis_smul _ (s t) (aT K.b X e) fun α => ?_
      have h := clause_one hC hD hI X hX hinv hc₁ hH e α
      simp only [show coarseChart (fun V => inner ℝ (lieBasis N α) (logSU (Ustar V e))) 1 = Gα Ustar e α
        from rfl] at h
      simp only [h, sum_pow_ite, magTildeA1_eq, hs]
    · rw [expMul_one_apply, magField_eq_expMul]
      simp only [extendZero, dif_pos hf, bS, hFe, Fι, Sum.elim_inl, Sum.elim_inr]
      congr 1
      refine sum_basis_smul _ (s t) (magA1 X f) fun α => ?_
      simp only [taylorInsert_cf, sum_pow_ite, hs]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [taylorCoeff, iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    rw [hpt 0]
    simp [hs]
  · have hst : ∀ t, s t = t := fun t => by simp [hs, show 1 ≤ n from hn]
    congr 1
    funext t
    rw [hpt t, hst t]

end YMFlow.M2.Proofs.FixedField.S3
