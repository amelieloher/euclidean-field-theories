module

public import SigmaModel.Proofs.Cal.ScalarBump.Lambda
public import SigmaModel.Proofs.Cal.ScalarBump.Numbers

/-!
# The clock and the deterministic ratio, for `CalScalarBump`

P2:L5113–5119: the scalar `lambda` is the ratio of the two conditional means from a constant
configuration `⌈log² b⌉` levels later; it tends to one.
-/

public section

namespace SigmaModel.CalScalarBump

open MeasureTheory ProbabilityTheory Filter
open SigmaModel.Compact SigmaModel.Stiff SigmaModel.Cal
open scoped ENNReal NNReal RealInnerProductSpace Topology

variable {s : Schedule} {hs : s.Valid} {D : Chain s hs} {E : Reference D true} {r : Rules}

theorem CL_pos (hr : r.Valid) : 0 < r.CL := hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- The couplings grow linearly in the depth. -/
theorem clock (hr : r.Valid) (hE : E.Valid r) (l : Fin (s.J+1)) :
    s.H ≤ D.b l.val ∧ s.H + (depth l : ℝ) ≤ r.CL * D.b l.val ∧
      D.b l.val ≤ r.CL * (s.H + depth l) := by
  have h := hE.1.2.2.2.2.2.2.2.2.2.1
  have hl : l.val ≤ s.J := Nat.lt_succ_iff.1 l.isLt
  obtain ⟨-, h1, h2⟩ := h.2.2.2.2.1 l.val hl
  refine ⟨h.2.2.1 l.val hl, ?_, h2⟩
  rw [mul_comm]
  exact (div_le_iff₀ (CL_pos hr)).1 h1

theorem b_le_of_le (hr : r.Valid) (hE : E.Valid r) {i k : Fin (s.J+1)} (hik : i ≤ k) :
    D.b k.val ≤ r.CL^2 * D.b i.val := by
  have hd : (depth k : ℝ) ≤ depth i := by
    exact_mod_cast Nat.sub_le_sub_left (show i.val ≤ k.val from hik) s.J
  refine (clock hr hE k).2.2.trans ?_
  rw [sq, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((add_le_add le_rfl hd).trans (clock hr hE i).2.1) (CL_pos hr).le

theorem large_of_depth (hr : r.Valid) (hE : E.Valid r) (hH : 0 ≤ s.H) {i : Fin (s.J+1)}
    {bstar : ℝ} (h : ⌈r.CL * bstar⌉₊ ≤ depth i) : bstar ≤ D.b i.val := by
  have h1 : r.CL * bstar ≤ depth i := (Nat.le_ceil _).trans (by exact_mod_cast h)
  exact le_of_mul_le_mul_left (h1.trans ((le_add_of_nonneg_left hH).trans (clock hr hE i).2.1))
    (CL_pos hr)

/-- The bonds vanish at a constant start, P2:L5115. -/
theorem bondLp_const_le (hE : E.Valid r) (w : Fin (s.J+1)) (e : Sph s.n)
    (hV : constField w e ∈ levelSupport D r.t true w) (q : ℝ≥0) {c : ℝ} (hc : 0 ≤ c) :
    bondLp true w hs (E.givenV w (constField w e)) q ≤ c := by
  refine Real.iSup_le (fun b => ?_) hc
  have h0 : (fun z : Run s true => chord (z.v w) b) =ᵐ[E.givenV w (constField w e)]
      fun _ => 0 := by
    filter_upwards [givenV_ae hE w _ hV] with z hz
    rw [hz.1]
    simp [chord, constField]
  unfold euclidLp
  rw [eLpNorm_congr_ae h0]
  simpa using hc

/-- The conclusion of `CalBonds` at one order. -/
@[expose] def BondsAt (E : Reference D true) (r : Rules) (p : ℝ≥0) (C : ℝ) : Prop :=
  ∀ (w : Fin (s.J+1)) (ν : Measure (Level s true w)),
    Cal.Supported ν (levelSupport D r.t true w) →
    let μ := E.restart w ν
    (∀ i : Fin (s.J+1), i ≤ w → bondLp true i hs μ p ≤
        C * spinNoise (D.b i.val) + (1/2 : ℝ)^(w.val-i.val) * bondLp true w hs μ p) ∧
    ∀ i : Fin s.J, i.succ ≤ w →
      let g := s.grid hs true i
      fieldLpLe μ p (fun z (x : g.X) =>
          (z.v i.castSucc x : Amb s.n) - (z.v i.succ (g.index x) : Amb s.n))
        (C * (spinNoise (D.b (i.val+1 : ℕ)) + bondLp true i.succ hs μ p))

/-- The conclusion of `CalScalarControlled` at one order and the moment family `1`. -/
@[expose] def ControlledAt (E : Reference D true) (r : Rules) (p : ℝ≥0) (C : ℝ) : Prop :=
  ∀ (w : Fin (s.J+1)) (ν : Measure (Level s true w)),
    Cal.Supported ν (levelSupport D r.t true w) →
    let μ := E.restart w ν
    (∀ q : ℝ≥0, 1 ≤ q → bondLp true w hs μ q ≤ 1 * spinNoise (D.b w.val)) →
    ∀ i : Fin (s.J+1), i ≤ w →
    fieldLpLe μ p (fun z x => z.U D i x - (z.v i x : Amb s.n)) (C * spinNoise (D.b i.val))

/-- The scalar of the statement. -/
@[expose] noncomputable def lamOf {s : Schedule} {hs : s.Valid} {D : Chain s hs}
    (E : Reference D true) (r : Rules) (i : Fin (s.J+1)) : ℝ :=
  if h : i.val + longLag (D.b i.val) ≤ s.J then
    ratio E r i ⟨i.val + longLag (D.b i.val), by omega⟩
  else 1

/-- What is used about the ratio at one level. -/
structure GoodLevel (E : Reference D true) (r : Rules) (i w : Fin (s.J+1)) (ε : ℝ) : Prop where
  le : i ≤ w
  lag : w.val = i.val + longLag (D.b i.val)
  room : bumpLag (D.b i.val) ≤ depth i
  eq : lamOf E r i = ratio E r i w
  close : |lamOf E r i - 1| ≤ ε
  den : ⟪(north hs : Amb s.n), G1 E r i w (0, 0) (constField w (north hs))⟫ ≠ 0

theorem ratio_good (hr : r.Valid) {H H₀ Cc Cb : ℝ} (hCc : 0 ≤ Cc) (hCb : 0 ≤ Cb) (hHH : H₀ ≤ H)
    (hctl : ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs), H₀ ≤ s.H →
      ∀ E : Reference D true, E.Valid r → ControlledAt E r 1 Cc)
    (hbd : ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs), H₀ ≤ s.H →
      ∀ E : Reference D true, E.Valid r → BondsAt E r 1 Cb)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ bstar : ℝ, ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs), s.H = H →
      ∀ E : Reference D true, E.Valid r → ∀ i : Fin (s.J+1), bstar ≤ D.b i.val →
        ∃ w : Fin (s.J+1), GoodLevel E r i w ε := by
  have hCL := CL_pos hr
  set K' := Cb * (1 + Cb) * √(2 * r.CL^2) with hK'
  have hK'0 : 0 ≤ K' := by
    rw [hK']
    positivity
  set K := K' + Cc with hK
  have hK0 : 0 ≤ K := add_nonneg hK'0 hCc
  set η := min ε 1 / (2 * (K + 1)) with hη
  have hη0 : 0 < η := by
    rw [hη]
    have := lt_min hε one_pos
    positivity
  have hδ : (0 : ℝ) < 1 / (2 * r.CL) := by positivity
  have hev : ∀ᶠ b : ℝ in atTop, 0 < b ∧ logScale b ^ 2 + (H+1)/2 ≤ 1 / (2 * r.CL) * b ∧
      logScale b ^ 2 + 1 ≤ 1 / (2 * r.CL) * b ∧ (logScale b ^ 2 + 1) * (√b)⁻¹ ≤ η := by
    filter_upwards [eventually_gt_atTop 0, eventually_logsq_le hδ ((H+1)/2),
      eventually_logsq_le hδ 1, tendsto_lag_noise.eventually_le_const hη0] with b h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  obtain ⟨bstar, hbstar⟩ := eventually_atTop.1 hev
  refine ⟨bstar, fun s hs D hsH E hE i hb => ?_⟩
  set b := D.b i.val with hbdef
  obtain ⟨hb0, hbump, hlong, hnoise⟩ := hbstar b hb
  have hclock := clock hr hE i
  rw [hsH, ← hbdef] at hclock
  -- the clock: the depth is of order `b`
  have hdepth : b / r.CL ≤ H + depth i := by
    rw [div_le_iff₀ hCL, mul_comm]
    exact hclock.2.2
  have hhalf : 1 / (2 * r.CL) * b = b / r.CL / 2 := by
    field_simp
  rw [hhalf] at hbump hlong
  have hroom : bumpLag b ≤ depth i := by
    have h1 := bumpLag_le b
    have h2 : (bumpLag b : ℝ) ≤ depth i := by linarith
    exact_mod_cast h2
  have hlag : (longLag b : ℝ) ≤ b / r.CL / 2 := (longLag_le b).trans hlong
  have hroom' : longLag b ≤ depth i := (longLag_le_bumpLag b).trans hroom
  have hJ : i.val + longLag b ≤ s.J := by
    unfold depth at hroom'
    have := i.isLt
    omega
  set w : Fin (s.J+1) := ⟨i.val + longLag b, by omega⟩ with hw
  have hiw : i ≤ w := by
    rw [Fin.le_def]
    exact Nat.le_add_right _ _
  have hwv : w.val - i.val = longLag b := by
    change i.val + longLag b - i.val = longLag b
    omega
  set e := north hs
  have hV := const_mem (hs := hs) hr hE w e
  have hHs : H₀ ≤ s.H := hsH ▸ hHH
  have hdirac : E.restart w (Measure.dirac (constField w e)) = E.givenV w (constField w e) :=
    Measure.dirac_bind (Kernel.measurable _) _
  have hsup : Cal.Supported (Measure.dirac (constField w e)) (levelSupport D r.t true w) :=
    ⟨inferInstance, by rw [Measure.dirac_apply]; exact Set.indicator_of_notMem (not_not.2 hV) _⟩
  have hbonds := hbd s hs D hHs E hE w _ hsup
  have hcontrol := hctl s hs D hHs E hE w _ hsup
  simp only [hdirac] at hbonds hcontrol
  have hnoise0 (x : ℝ) : 0 ≤ spinNoise x := inv_nonneg.2 (Real.sqrt_nonneg _)
  have hctl1 := hcontrol (fun q _ => bondLp_const_le hE w e hV q
    (mul_nonneg zero_le_one (hnoise0 _))) i hiw
  set G := √(2 * r.CL^2) * (√b)⁻¹ with hG
  have hGle (l : Fin s.J) (_ : i ≤ l.castSucc) (hl : l.succ ≤ w) :
      spinNoise (D.b (l.val+1 : ℕ)) ≤ G := by
    have hlw : l.val + 1 ≤ i.val + longLag b := hl
    have hd : (depth i : ℝ) - longLag b ≤ depth l.succ := by
      have : depth i ≤ depth l.succ + longLag b := by
        unfold depth
        rw [Fin.val_succ]
        omega
      rw [sub_le_iff_le_add]
      exact_mod_cast this
    have hc := (clock hr hE l.succ).2.1
    rw [hsH, Fin.val_succ] at hc
    have hbl : b / (2 * r.CL^2) ≤ D.b (l.val+1 : ℕ) := by
      have h1 : b / r.CL / 2 ≤ r.CL * D.b (l.val+1 : ℕ) := by linarith
      rw [div_le_iff₀ (by positivity)]
      rw [div_div, div_le_iff₀ (by positivity)] at h1
      linarith
    have h0 : 0 < b / (2 * r.CL^2) := by positivity
    unfold spinNoise
    refine (inv_anti₀ (Real.sqrt_pos.2 h0) (Real.sqrt_le_sqrt hbl)).trans_eq ?_
    rw [hG, Real.sqrt_div hb0.le, inv_div, div_eq_mul_inv]
  have hratio := ratio_bounds hr hE hiw (0, 0) (Cc := Cc) (Cb := Cb) (G := G) hCb hctl1
    hbonds.1 hbonds.2 hGle
  rw [hwv, ← hbdef] at hratio
  set N := ⟪(e : Amb s.n), G0 E r i w (0, 0) (constField w e)⟫ with hN
  set Dn := ⟪(e : Amb s.n), G1 E r i w (0, 0) (constField w e)⟫ with hDn
  have hg : spinNoise b ≤ η := by
    refine le_trans ?_ hnoise
    exact le_mul_of_one_le_left (hnoise0 b) (le_add_of_nonneg_left (sq_nonneg _))
  have hlagg : (longLag b : ℝ) * (√b)⁻¹ ≤ η :=
    le_trans (mul_le_mul_of_nonneg_right (longLag_le b) (hnoise0 b)) hnoise
  have hηK : η * (2 * (K + 1)) = min ε 1 := by
    rw [hη]
    field_simp
  have hDn1 : |Dn - 1| ≤ 1/2 := by
    refine hratio.2.trans ?_
    have h1 : (longLag b : ℝ) * (Cb * (1 + Cb) * G) = K' * ((longLag b : ℝ) * (√b)⁻¹) := by
      rw [hG, hK']
      ring
    rw [h1]
    refine (mul_le_mul_of_nonneg_left hlagg hK'0).trans ?_
    have h2 : K' * η ≤ (K + 1) * η :=
      mul_le_mul_of_nonneg_right (by linarith) hη0.le
    have h3 := min_le_right ε 1
    linarith
  have hDnlow : 1/2 ≤ Dn := by
    have := (abs_le.1 hDn1).1
    linarith
  have hDn0 : (0 : ℝ) < Dn := by linarith
  have hlam : lamOf E r i = ratio E r i w := by
    unfold lamOf
    exact dite_eq_left hJ
  refine ⟨w, hiw, rfl, hroom, hlam, ?_, hDn0.ne'⟩
  rw [hlam]
  change |N / Dn - 1| ≤ ε
  have h1 : N / Dn - 1 = (N - Dn) / Dn := by
    rw [sub_div, div_self hDn0.ne']
  rw [h1, abs_div, abs_of_pos hDn0, div_le_iff₀ hDn0]
  refine (hratio.1.trans (mul_le_mul_of_nonneg_left hg hCc)).trans ?_
  have h2 : Cc * η ≤ (K + 1) * η := mul_le_mul_of_nonneg_right (by linarith) hη0.le
  have h3 := min_le_left ε 1
  have h4 : ε * (1/2) ≤ ε * Dn := mul_le_mul_of_nonneg_left hDnlow hε.le
  linarith

end SigmaModel.CalScalarBump
