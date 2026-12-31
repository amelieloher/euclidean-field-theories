module

public import SigmaModel.Proofs.Count.RunRecursion.Recovery
public import SigmaModel.Statements.Count.Chain
public import SigmaModel.Proofs.Count.IntrinsicSmooth.Intrinsic

/-! # CountRunRecursion (L6944, L7060, L7094–L7099)
Reindex the forward recursion by the number of observations remaining. -/

@[expose] public section

namespace SigmaModel.CountRunRecursionAux.RunContext

variable {n : ℕ} (F : RunContext n)

private noncomputable abbrev actualChain (D : Matrix (Fin 2) (Fin 2) ℤ) (hD : D.det ≠ 0) :=
  countLatticeChain F.g F.φ F.s.L F.s.N D (zero_lt_two.trans_le F.hL) hD

private theorem actual_prefix (D : Matrix (Fin 2) (Fin 2) ℤ) (hD : D.det ≠ 0)
    (w : ℝ) (hw : 3 ≤ w) (hN : 1 ≤ F.s.N)
    (hp : CountRunPeriods (n := n) F.φ F.s.L F.s.H (max F.C₀ F.C) D w) :
    F.ChainPrefix (F.actualChain D hD) (fun i => (F.s.L : ℝ) ^ (F.s.N - i) * w) F.s.N := by
  have h := countChain_admitted (P := F.s.P) (Dlog := F.s.D) (zero_lt_two.trans_le F.hL)
    hD hN (by linarith) hp F.g
  refine ⟨⟨le_rfl, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · change (F.actualChain D hD).IsCompatible F.T.formal.grid F.s.N
    rw [F.regular.2.1]
    exact h.compatible
  · intro k hk
    exact (h.long k hk).mono (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Nat.cast_nonneg _))
  · intro k hk _
    cases k with
    | zero => omega
    | succ k => exact (hp (F.s.N - (k + 1))).1
  · intro k _ _
    have hL : (1 : ℝ) ≤ F.s.L := by exact_mod_cast (show 1 ≤ F.s.L by have := F.hL; omega)
    exact hw.trans (le_mul_of_one_le_left (by linarith) (one_le_pow₀ hL))
  · intro k _ _
    exact (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)).trans
      (hp (F.s.N - k)).2.1
  · intro k _ hk
    rw [← mul_assoc, ← pow_succ', show F.s.N - (k + 1) + 1 = F.s.N - k by omega]

private theorem site_eq (D : Matrix (Fin 2) (Fin 2) ℤ) (hD : D.det ≠ 0)
    {i j : ℕ} (hi : 0 < i) (he : F.s.N - i = j) :
    (F.actualChain D hD).Grp i = CountRemaining F.s.L D j :=
  (countRunLevelSites F.g F.φ D _ hD hi).trans (congrArg (CountRemaining F.s.L D) he)

private def reindex (D : Matrix (Fin 2) (Fin 2) ℤ) (hD : D.det ≠ 0)
    {i j : ℕ} (hi : 0 < i) (he : F.s.N - i = j)
    (a : CountRemainder n ((F.actualChain D hD).Grp i)) :
    CountRemainder n (CountRemaining F.s.L D j) :=
  cast (congrArg (CountRemainder n) (F.site_eq D hD hi he)) a

private theorem reindex_congr (D : Matrix (Fin 2) (Fin 2) ℤ) (hD : D.det ≠ 0)
    {i i' j : ℕ} (hi : 0 < i) (hi' : 0 < i') (he : F.s.N - i = j)
    (he' : F.s.N - i' = j) (h : i = i')
    (a : (k : ℕ) → CountRemainder n ((F.actualChain D hD).Grp k)) :
    F.reindex D hD hi he (a i) = F.reindex D hD hi' he' (a i') := by
  subst i'
  rfl

private theorem reindex_admitted (D : Matrix (Fin 2) (Fin 2) ℤ) (hD : D.det ≠ 0)
    {i j : ℕ} (hi : 0 < i) (he : F.s.N - i = j)
    (a : CountRemainder n ((F.actualChain D hD).Grp i)) (w : ℝ)
    (ha : a.Admitted ((F.actualChain D hD).per i) F.T.formal.sym F.s i 8 64 2 w) :
    (F.reindex D hD hi he a).Admitted (remainingPeriods F.s.L D j)
      F.T.formal.sym F.s i 8 64 2 w := by
  subst j
  cases i with
  | zero => omega
  | succ i => exact ha

private theorem reindex_observed (D : Matrix (Fin 2) (Fin 2) ℤ) (hD : D.det ≠ 0)
    {i j : ℕ} (hi : 0 < i) (he : F.s.N - i = j)
    (a : CountRemainder n ((F.actualChain D hD).Grp i))
    (ha : F.Observed (F.actualChain D hD) i a) :
    letI := remainingFintype F.s.L D (zero_lt_two.trans_le F.hL) hD j
    ∀ q : Config (CountRemaining F.s.L D j) n,
      (((F.actualChain D hD).observed F.K.grid F.b ((F.actualChain D hD).gibbs F.β) i
        (q ∘ cast (F.site_eq D hD hi he)) : ℝ) : ℂ) =
      (Real.exp ((F.Y i).vol * Fintype.card (CountRemaining F.s.L D j)) : ℂ) *
        (F.reindex D hD hi he a).density (remainingPeriods F.s.L D j) F.K i (F.b i)
          (F.s.u i) q := by
  subst j
  cases i with
  | zero => omega
  | succ i => exact ha

private theorem reindex_update_aux (D : Matrix (Fin 2) (Fin 2) ℤ)
    {k l k' l' : ℕ} (hk : k = k') (hl : l = l') (X : StepData)
    (a : CountRemainder n (CountRemaining F.s.L D k))
    (b : CountRemainder n (CountRemaining F.s.L D l)) (v : ℝ)
    (hs : b = (F.all _ _ X (remainingPeriods F.s.L D k)
      (remainingPeriods F.s.L D l) a).remainder ∧
      (F.all _ _ X (remainingPeriods F.s.L D k) (remainingPeriods F.s.L D l) a).strength =
        (v : ℂ)) :
    let a' := cast (congrArg (fun j => CountRemainder n (CountRemaining F.s.L D j)) hk) a
    let b' := cast (congrArg (fun j => CountRemainder n (CountRemaining F.s.L D j)) hl) b
    let out := F.all _ _ X (remainingPeriods F.s.L D k') (remainingPeriods F.s.L D l') a'
    b' = out.remainder ∧ out.strength = (v : ℂ) := by
  subst k'
  subst l'
  exact hs

private theorem reindex_update (D : Matrix (Fin 2) (Fin 2) ℤ) (hD : D.det ≠ 0)
    {i j : ℕ} (hi : 0 < i) (he : F.s.N - i = j + 1) (he' : F.s.N - (i + 1) = j)
    (a : CountRemainder n ((F.actualChain D hD).Grp i))
    (b : CountRemainder n ((F.actualChain D hD).Grp (i + 1)))
    (hs : b = (F.update (F.actualChain D hD) i a).remainder ∧
      (F.update (F.actualChain D hD) i a).strength = (F.b (i + 1) : ℂ)) :
    let out := F.all _ _ (F.stepData i) (remainingPeriods F.s.L D (j + 1))
      (remainingPeriods F.s.L D j) (F.reindex D hD hi he a)
    F.reindex D hD (by omega : 0 < i + 1) he' b = out.remainder ∧
      out.strength = (F.b (i + 1) : ℂ) := by
  cases i with
  | zero => omega
  | succ i => exact F.reindex_update_aux D he he' (F.stepData (i + 1)) a b _ hs

theorem actual_run (hI : CountIntrinsic.Stmt)
    (D : Matrix (Fin 2) (Fin 2) ℤ) (hD : D.det ≠ 0) (w : ℝ) (hw : 3 ≤ w)
    (hN : 1 ≤ F.s.N)
    (hp : CountRunPeriods (n := n) F.φ F.s.L F.s.H (max F.C₀ F.C) D w) :
    ∃ p : (j : ℕ) → CountRemainder n (CountRemaining F.s.L D j),
      CountRun F.all F.T F.Cl F.s D F.W F.Kc w F.b p ∧
      CountRunObserved F.g F.φ F.T F.Cl F.s D hD (zero_lt_two.trans_le F.hL) F.β F.b F.Y p := by
  let X := F.actualChain D hD
  obtain ⟨B, hB⟩ := F.states hI F.s.N (by omega) le_rfl
  obtain ⟨a, ha⟩ := hB X _ (F.actual_prefix D hD w hw hN hp)
  let p (j : ℕ) : CountRemainder n (CountRemaining F.s.L D j) :=
    if hj : j < F.s.N then
      F.reindex D hD (show 0 < F.s.N - j by omega) (Nat.sub_sub_self hj.le) (a (F.s.N - j))
    else ⟨0,0,0,0,0,0⟩
  have hp' (j : ℕ) (hj : j < F.s.N) :
      p j = F.reindex D hD (show 0 < F.s.N - j by omega) (Nat.sub_sub_self hj.le)
        (a (F.s.N - j)) := by simp [p, hj]
  refine ⟨p, ⟨?_, ?_⟩, ?_⟩
  · intro j hj
    rw [hp' j hj]
    have h := ha.valid (F.s.N - j) (by omega) (by omega)
    rw [Nat.sub_sub_self hj.le] at h
    exact F.reindex_admitted D hD _ _ _ _ h
  · intro j hj
    dsimp only
    let i := F.s.N - (j + 1)
    have hi : 0 < i := by dsimp [i]; omega
    have he : F.s.N - i = j + 1 := Nat.sub_sub_self (by omega)
    have he' : F.s.N - (i + 1) = j := by dsimp [i]; omega
    have hio : i + 1 = F.s.N - j := by dsimp [i]; omega
    have hb := F.reindex_update D hD hi he he' (a i) (a (i + 1))
      (ha.step i hi (by dsimp [i]; omega))
    have h₁ : p (j + 1) = F.reindex D hD hi he (a i) := hp' (j + 1) hj
    have h₂ : p j = F.reindex D hD (by omega : 0 < i + 1) he' (a (i + 1)) := by
      rw [hp' j (by omega)]
      exact F.reindex_congr D hD _ _ _ _ hio.symm a
    rw [h₁, h₂]
    exact hb
  · intro j hj
    dsimp only
    rw [hp' j hj]
    exact F.reindex_observed D hD _ _ _ (ha.observed (F.s.N - j) (by omega) (by omega))

end SigmaModel.CountRunRecursionAux.RunContext

namespace SigmaModel

open CountRunRecursionAux

theorem CountRunRecursion.proof : CountRunRecursion.Stmt := by
  have hI := CountIntrinsic.proof
  intro n hn φ hφ Cl hCl L hL hEven T V hT hV σ C hC hcoef all e v h hA
    H P Dlog W Kc C₀ hH hC₀ hRestore
    D hD w hw hl hperiod β hβ N s hN b b' Y Y' hb hb' hrange hprefix
  let mk (Q : CountTower) (g : CountGridKind) (hg : g = .plus ∨ g = .minus)
      (hQ : Q = T ∨ Q = V) (hr : Q.IsRegular g φ n L Cl) (c : ℕ → ℝ)
      (Z : ℕ → BulkPart ℝ n) (hco : ∀ i, CoefBound (Q.formal.poly i) σ C)
      (hc : ∀ i ≤ N, s.InRange i (c i))
      (hp : ∀ i ≤ N, (Q.rules Cl).HasPrefix s C β c Z i) : RunContext n := {
    s := s
    φ := φ
    g := g
    kind := hg
    Cl := Cl
    T := Q
    regular := hr
    hn := hn
    hL := hL
    hH := hH
    hCl := hCl
    σ := σ
    C := C
    C₀ := C₀
    coeff := hco
    β := β
    b := c
    Y := Z
    range := hc
    prefixes := hp
    all := all
    W := W
    Kc := Kc
    e := e
    v := v
    frame := h
    uses := hA
    restores := by
      intro i hi hiN G G' _ _ _ _ U U' w w' hc' hl hl' hw hm hm'
      change i < N at hiN
      have hsum : i + (N - i) = N := Nat.add_sub_of_le hiN.le
      have hsub : N - i - 1 = N - (i + 1) := by omega
      have hR := hRestore (N - i) (by omega) G G' U U' w w' hc' hl hl' hw hm
        (by rw [hsub]; exact hm') i hi
      dsimp only at hR
      rw [hsum] at hR
      exact hR (c i) (hc i hiN.le) Q hQ
    }
  let F := mk T .plus (.inl rfl) (.inl rfl) hT b Y (fun i => (hcoef i).1)
    (fun i hi => (hrange i hi).1) (fun i hi => (hprefix i hi).1)
  let F' := mk V .minus (.inr rfl) (.inr rfl) hV b' Y' (fun i => (hcoef i).2)
    (fun i hi => by rw [← (hrange i hi).2.1]; exact (hrange i hi).1)
    (fun i hi => (hprefix i hi).2)
  obtain ⟨p, hp, hpo⟩ := F.actual_run hI D hD w hw hN hperiod
  obtain ⟨q, hq, hqo⟩ := F'.actual_run hI D hD w hw hN hperiod
  exact ⟨p, q, hp, hq, hpo, hqo⟩

end SigmaModel


