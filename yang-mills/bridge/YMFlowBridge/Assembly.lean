/-
Uses OpenAI's library (`YM`, Apache License 2.0, commit 3456e5e7) and the helper files in `Formal`;
nothing is copied from them.
-/
import YMFlowBridge.Statements.Group
import YMFlowBridge.Statements.Params
import YMFlowBridge.Statements.Average
import YMFlowBridge.Statements.Flow
import YMFlowBridge.Statements.Admissible
import YMFlowBridge.Statements.Hessian

/-!
# T11. The assembly: the instance of `Construction N ε` from the statements before it

`assembly` proves `Nonempty (Construction (n+2) ε)` from the statements T0(b), T1, T2, T3, T7, T9, T9F, T10 and TW,
taken as hypotheses (the structure `Inputs n`). The constants are chosen in this order, each from statements whose
arguments are already chosen:

1. the sheet `p` (first index 4, penalty 1) and the floor `B₁` (T1);
2. the floor `B₂` for the drift (T2, with `p`, `ε`);
3. the odd block factor `b = 2(B₁ + B₂ + 3) + 1`, `r = 4`, `R₀ = 8`;
4. `c₀, C₀, C_j⁰, h_*` (T10, with `p`, `b`) and `c_W, C_W, C_j^W` (TW); then `c = min(c₀, c_W)`,
   `C = max(C₀, C_W, 1)`, `C_j = max(C_j⁰, C_j^W, 1)`;
5. `B₀ = max(h_*, 12)` and the prefix family `F` with `B₀ ≤ F.bar` (T1, with `b`, `B₀`); `β_* = F.bar`;
6. `L₀ = max(20, 4(F.M + 1))` (T3);
7. `δ₀, q, δ₁, C_q, ψ` (T7, with `p`, `b`; they do not depend on 4–6).

Then for each `n ≥ 1`, `L'`, `β`: the period index `v` (T3), the run `us` (T9), its law (T9F) and its
admissibility (T10). `bridge` writes `N = n + 2`; its type is exactly the final statement `T11.Stmt`.

T10 is one input. Two of its parts are proved from their
own parts in Lean (`T10_2b.of_parts` in `Statements/Hessian.lean`, `T10_2c.of_parts` in
`Statements/Admissible.lean`); `Statements/Hessian.lean` is imported here so that the whole graph is compiled with
the assembly.
-/

noncomputable section

namespace Bridge

open YMFlow YM YM.RG YM.RG.Supply

/-- The statements which the assembly uses, for `N = n + 2`. -/
structure Inputs (n : ℕ) : Prop where
  t0b : T0b.Stmt
  t1 : T1.Stmt n
  t2 : T2.Stmt n
  t3 : T3.Stmt n
  t7 : T7.Stmt n
  t9 : T9.Stmt n
  t9f : T9F.Stmt n
  t10 : T10.Stmt n
  tw : TW.Stmt n

/-- **T11.** The final statement of the Bridge. -/
def T11.Stmt : Prop :=
  ∀ N, 2 ≤ N → ∀ ε, 0 < ε → ε ≤ 1/4 → Nonempty (YMFlow.Construction N ε)

/-- `h_m = hatBeta (nn - m)`: the Core's numbers `h_m` are OpenAI's `hatBeta` at the native level `nn - m`. -/
theorem hseq_eq_hat {n : ℕ} (t0b : T0b.Stmt) {p : Sheet (G n)} {b : ℕ+} (F : HS.PrefixFamily p b)
    {nn k : ℕ} (hk : k ≤ nn) :
    hseq (n + 2) b F.bar nn k = (F.levels nn).clock.hatBeta (nn - k) := by
  have h := F.hat nn (nn - k) (Nat.sub_le nn k)
  simp only [HS.H] at h
  rw [h, hseq, ← t0b n, Nat.cast_sub hk]
  ring

theorem assembly (n : ℕ) (H : Inputs n) (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 1 / 4) :
    Nonempty (Construction (n + 2) ε) := by
  -- 1, 2: the sheet and the floors
  obtain ⟨p, hfirst, hpen, B₁, hB₁⟩ := H.t1
  obtain ⟨B₂, hB₂⟩ := H.t2 p ε hε
  -- 3: the block factor
  let b : ℕ+ := ⟨2 * (B₁ + B₂ + 3) + 1, by omega⟩
  have hb3 : 3 ≤ (b : ℕ) := by show 3 ≤ 2 * (B₁ + B₂ + 3) + 1; omega
  have ho : Odd (b : ℕ) := ⟨B₁ + B₂ + 3, rfl⟩
  have hbB₁ : B₁ ≤ b.val := by show B₁ ≤ 2 * (B₁ + B₂ + 3) + 1; omega
  have hbB₂ : B₂ ≤ b.val := by show B₂ ≤ 2 * (B₁ + B₂ + 3) + 1; omega
  -- 4: the constants of Definition d.admissible
  obtain ⟨c₀, C₀, Cj₀, hstar, hc₀, H10⟩ := H.t10 p hfirst hpen b
  obtain ⟨cW, CW, CjW, hcW, HW⟩ := H.tw
  have hc : 0 < min c₀ cW := lt_min hc₀ hcW
  -- 5, 6: the prefix family, `β_*` and `L₀`
  obtain ⟨F, hF⟩ := hB₁ b hbB₁ ho (max hstar 12)
  obtain ⟨hL₀pos, hL₀4, hper⟩ := H.t3 p b F
  -- 7: Axiom a.average
  have avg := H.t7 p b hb3 ho
  obtain ⟨δ₀, hδ₀, q, hqloc, hqflat, hsmooth, hCq, ψ, hψ, hgrad⟩ := avg.flat
  have h12 : (12 : ℝ) ≤ F.bar := (le_max_right _ _).trans hF
  refine ⟨{
    two_le_N := by omega
    ε_pos := hε
    ε_le := hε'
    b := b
    b_odd := ho
    three_le_b := hb3
    R₀ := 8
    r := 4
    four_le_r := le_rfl
    Q := Q (n := n) p.kernel b hb3 ho
    Q_meas := avg.meas
    Q_local := avg.local_
    Q_gauge := avg.gauge
    Q_sym := avg.sym
    δ₀ := δ₀
    δ₀_pos := hδ₀
    q := q
    q_local := hqloc
    Q_flat := hqflat
    q_smooth := hsmooth
    Cq := hCq.choose
    q_bound := hCq.choose_spec
    Q_one := avg.one
    ψ := ψ
    q_deriv := hψ
    Tbar_grad := hgrad
    βstar := F.bar
    three_le_βstar := by linarith
    L₀ := periodFloor F
    L₀_pos := hL₀pos
    four_dvd_L₀ := hL₀4
    c := min c₀ cW
    C := max (max C₀ CW) 1
    Cj := fun j => max (max (Cj₀ j) (CjW j)) 1
    c_pos := hc
    C_pos := lt_of_lt_of_le one_pos (le_max_right _ _)
    Cj_pos := fun j => lt_of_lt_of_le one_pos (le_max_right _ _)
    wilson := HW _ _ _ hc (min_le_right _ _) ((le_max_right _ _).trans (le_max_left _ _))
      (fun j => (le_max_right _ _).trans (le_max_left _ _))
    step := ?step }⟩
  intro nn hnn L' hL' β hβ1 hβ2
  -- the period index (T3) and the run (T9)
  obtain ⟨v, hv, -⟩ := hper nn L' hL'
  have htop : (F.levels nn).clock.hatBeta nn = hseq (n + 2) b F.bar nn 0 := by
    rw [hseq_eq_hat H.t0b F (Nat.zero_le nn), Nat.sub_zero]
  obtain ⟨us, hus_beta, hus_eval, hrec⟩ :=
    H.t9 p b F nn hnn v β ⟨by rw [htop]; exact hβ1, by rw [htop]; exact hβ2⟩
  refine ⟨fun m => (us (nn - m)).beta, hus_beta, ?_⟩
  intro m hm
  have hmn : m < nn := hm.1
  -- all coefficients above the native level `nn - (m+1)` are in their bands
  have hbands : ∀ j, nn - (m + 1) < j → j ≤ nn →
      (us j).beta ∈ Shoot.band (F.levels nn) j := by
    intro j hj1 hj2
    have hk := hm.2 (nn - j) (by omega)
    have e : nn - (nn - j) = j := by omega
    rw [hseq_eq_hat H.t0b F (Nat.sub_le nn j), e] at hk
    have hb : (fun m => (us (nn - m)).beta) (nn - j) = (us j).beta := by
      show (us (nn - (nn - j))).beta = (us j).beta
      rw [e]
    rw [hb] at hk
    exact hk
  obtain ⟨hlives, hrel⟩ := hrec (nn - (m + 1)) (by omega) hbands
  -- the law of `U_{m+1}` (T9F)
  obtain ⟨hside, hpos, hcont, henergy⟩ :=
    H.t9f p hfirst hpen b hb3 ho F avg.meas nn v L' hv us (by rw [hus_beta]; exact hus_eval)
      (fun i hi hb => (hrec i hi hb).2) (fun m => (us (nn - m)).beta) (fun _ => rfl) m hm
  -- admissibility (T10)
  have hadm := H10 (min c₀ cW) (max (max C₀ CW) 1) (fun j => max (max (Cj₀ j) (CjW j)) 1) hc
    (min_le_left _ _) ((le_max_left _ _).trans (le_max_left _ _))
    (fun j => (le_max_left _ _).trans (le_max_left _ _)) F ((le_max_left _ _).trans hF)
    nn v (nn - (m + 1)) (us (nn - (m + 1))) (us (nn - (m + 1) + 1))
    ⟨by omega, hlives, hrel, hbands _ (by omega) (by omega), hpos, hcont⟩ _ hside
    (Real.log (repMass (us (nn - (m + 1)))))
  refine ⟨⟨_, henergy, hadm⟩, ?_⟩
  -- the drift (Relays.drift, T2, T0(b))
  have hd := hrel.drift
  have hblock : (F.levels nn).S.block (nn - (m + 1)) = b := F.block nn _ (by omega)
  have hparams : ((F.levels nn).params (nn - (m + 1) + 1)).drift = (p.profile p.first).drift := by
    show ((F.levels nn).clock.stage ((F.levels nn).clock.J (nn - (m + 1) + 1))).drift = _
    rw [F.index nn _ (by omega), F.stage nn]
  rw [hblock, hparams] at hd
  have e : nn - m = nn - (m + 1) + 1 := by omega
  have hB := hB₂ b hbB₂
  rw [H.t0b n] at hd hB
  show |(us (nn - (m + 1))).beta - (us (nn - m)).beta + kappa (n + 2) * Real.log b| ≤
    ε * kappa (n + 2) * Real.log b
  rw [e]
  have hneg : (us (nn - (m + 1))).beta - (us (nn - (m + 1) + 1)).beta + kappa (n + 2) * Real.log b =
      -((us (nn - (m + 1) + 1)).beta - (us (nn - (m + 1))).beta - kappa (n + 2) * Real.log b) := by ring
  rw [hneg, abs_neg]
  calc _ ≤ (p.profile p.first).drift := hd
    _ ≤ ε * (kappa (n + 2) * Real.log b) := hB
    _ = ε * kappa (n + 2) * Real.log b := by ring

/-- **The Bridge from its statements**: if the statements of `Inputs n` hold for every `n`, then the final
statement holds. -/
theorem bridge (H : ∀ n, Inputs n) : T11.Stmt := by
  intro N hN ε hε hε'
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
  exact assembly n (H n) ε hε hε'

end Bridge
