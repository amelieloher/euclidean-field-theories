module

public import SigmaModel.Proofs.Count.RunRecursion.Context

/-! # One restored step of CountRunRecursion and recovery of its bulk scalars (L6944, L7060). -/

@[expose] public section

open Filter MeasureTheory
open scoped Topology

namespace SigmaModel.CountRunRecursionAux.RunContext

variable {n : ℕ} (F : RunContext n)

noncomputable def nextStrength (i : ℕ) (D : BulkPart ℂ n) : ℂ :=
  ((F.stepData i).restoration D F.frame).strength

noncomputable def nextBulk (i : ℕ) (D : BulkPart ℂ n) : BulkPart ℂ n :=
  (F.stepData i).nextBulk D F.frame

noncomputable def nextZero (i : ℕ) (D : BulkPart ℂ n) : BulkPart ℂ n :=
  { F.nextBulk i D with vol := 0 }

noncomputable def nextVolume (i : ℕ) (D : BulkPart ℂ n) : ℝ :=
  (F.Y i).vol * (F.s.L : ℝ) ^ 2 + (F.nextBulk i D).vol.re

structure Restored (X : TorusChain) (w : ℕ → ℝ) (i : ℕ)
    (D : BulkPart ℂ n) (out : CountStepResult n (X.Grp (i + 1))) : Prop where
  strength : out.strength = F.nextStrength i D
  volume : out.volume = (F.nextBulk i D).vol
  bulk : out.remainder.bulk = F.nextZero i D
  strength_real : out.strength.im = 0
  volume_real : out.volume.im = 0
  strength_pos : 0 < out.strength.re
  real : out.remainder.IsReal
  valid : out.remainder.Admitted (X.per (i + 1)) F.T.formal.sym F.s (i + 1) 8 64 2
    (w (i + 1))
  observed : ∀ q, ((X.observed F.K.grid F.b (X.gibbs F.β) (i + 1) q : ℝ) : ℂ) =
    (Real.exp (F.nextVolume i D * Fintype.card (X.Grp (i + 1))) : ℂ) *
      out.remainder.density (X.per (i + 1)) F.K (i + 1) out.strength.re (F.s.u (i + 1)) q

theorem restore {X : TorusChain} {w : ℕ → ℝ} {i : ℕ} (hi : 0 < i)
    {a : (k : ℕ) → CountRemainder n (X.Grp k)} {D : BulkPart ℂ n}
    (hX : F.ChainPrefix X w (i + 1)) (h : F.State X w i a D) :
    F.Restored X w i D (F.update X i (a i)) := by
  let out := F.update X i (a i)
  have hcoarse := hX.valid.compatible i (by omega : i < i + 1)
  rw [F.grid i hi] at hcoarse
  have hr := F.restores i hi (by have := hX.valid.le; omega)
    _ _ (X.per i) (X.per (i + 1)) (w i) (w (i + 1)) hcoarse
    (hX.long i hi (by omega)) (hX.long (i + 1) (by omega) le_rfl)
    (hX.ratio i hi (by omega)) (hX.margin i hi (by omega))
    (hX.margin (i + 1) (by omega) le_rfl)
  have hAd := h.valid i hi le_rfl
  let _ : Nonempty (Sph n) := ⟨tilt F.frame 0⟩
  have hl := lower_admitted (F.u_pos i) (F.δ_pos i).le (F.ω_pos i).le hAd
  have hl' : (a i).Admitted (X.per i) F.T.formal.sym F.s i 7 32 (2 + 2) (w i) := by
    rw [show (2 : ℝ) + 2 = 4 by norm_num]
    exact hl
  obtain ⟨hpos, _, hreal, hid, _⟩ := hr.1 (a i) hl'
  have houtAd := enlarge_admitted (F.δ_pos (i + 1)).le (F.ω_pos (i + 1)).le
    (hr.2 (a i) hAd)
  obtain ⟨hbr, hvr, hrr⟩ := hreal (h.real i hi le_rfl)
  obtain ⟨hs, hv, hbs, hbc, _, _⟩ := F.uses _ _ (F.stepData i)
    (X.per i) (X.per (i + 1)) (a i)
  change out.strength = _ at hs
  change out.volume = _ at hv
  change out.remainder.bulkSmooth = _ at hbs
  change out.remainder.bulkCover = _ at hbc
  rw [h.bulk] at hs hv hbs hbc
  have hbulk : out.remainder.bulk = F.nextZero i D := by
    unfold CountRemainder.bulk nextZero nextBulk
    simp only [hbs, hbc]
  have hstr : out.strength = (out.strength.re : ℂ) := by
    apply Complex.ext
    · simp
    · exact hbr
  have hvol : out.volume = (out.volume.re : ℂ) := by
    apply Complex.ext
    · simp
    · exact hvr
  have hb : 0 < out.strength.re := by
    change F.b i / 2 ≤ out.strength.re at hpos
    linarith [F.b_pos i (by have := hX.valid.le; omega)]
  refine ⟨hs, hv, hbulk, hbr, hvr, hb, hrr, houtAd, ?_⟩
  intro q
  have hobs := funext (h.observed i hi le_rfl)
  have hcard := card_coarse (X.per i) (X.per (i + 1)) (F.lawful i hi) hcoarse
  have hcost : (F.Y i).vol * (Fintype.card (X.Grp i) : ℝ) +
      out.volume.re * Fintype.card (X.Grp (i + 1)) =
      F.nextVolume i D * Fintype.card (X.Grp (i + 1)) := by
    rw [hcard, nextVolume, nextBulk, ← hv]
    push_cast
    ring
  rw [TorusChain.observed, observe_real_cast, hobs, observe_const_mul]
  change (Real.exp ((F.Y i).vol * Fintype.card (X.Grp i)) : ℂ) *
    (F.stepData i).g.observe (X.per i) (X.per (i + 1)) (F.b i)
      (fun x => (a i).density (X.per i) F.K i (F.b i) (F.s.u i) x) q = _
  rw [show (F.stepData i).g.observe (X.per i) (X.per (i + 1)) (F.b i)
      (fun x => (a i).density (X.per i) F.K i (F.b i) (F.s.u i) x) q =
      out.density (X.per (i + 1)) (F.stepData i) (F.T.formal.poly (i + 1)) q from hid q]
  have hdf : out.density (X.per (i + 1)) (F.stepData i) (F.T.formal.poly (i + 1)) q =
      (X.per (i + 1)).densityForm F.K.geom (i + 1) F.K.sym out.strength.re
        (F.s.u (i + 1)) (F.K.poly (i + 1)) out.volume out.remainder.smooth out.remainder.cover q := by
    unfold CountStepResult.density
    rw [hstr]
    simp only [Complex.ofReal_re]
    exact Periods.strengthForm_ofReal _ _ _ _ _ _ _ _ _ _ _
  rw [hdf, densityForm_volume]
  have hv' : Complex.exp (out.volume * Fintype.card (X.Grp (i + 1))) =
      (Real.exp (out.volume.re * Fintype.card (X.Grp (i + 1))) : ℂ) := by
    rw [hvol]
    simp only [Complex.ofReal_re, Complex.ofReal_exp, Complex.ofReal_mul,
      Complex.ofReal_natCast]
  rw [hv', ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, hcost]
  rfl

theorem extend {X : TorusChain} {w : ℕ → ℝ} {i : ℕ} (_hi : 0 < i)
    {a : (k : ℕ) → CountRemainder n (X.Grp k)} {D : BulkPart ℂ n}
    (h : F.State X w i a D) (hr : F.Restored X w i D (F.update X i (a i)))
    (hb : F.nextStrength i D = (F.b (i + 1) : ℂ))
    (hv : F.nextVolume i D = (F.Y (i + 1)).vol) :
    ∃ a', F.State X w (i + 1) a' (F.nextZero i D) := by
  let out := F.update X i (a i)
  let a' (k : ℕ) : CountRemainder n (X.Grp k) :=
    if h : k = i + 1 then h.symm ▸ out.remainder else a k
  have hnew : a' (i + 1) = out.remainder := by simp [a']
  have hold (k : ℕ) (hk : k ≤ i) : a' k = a k := by
    simp [a', show k ≠ i + 1 by omega]
  have hb' : out.strength = (F.b (i + 1) : ℂ) := hr.strength.trans hb
  refine ⟨a', ⟨by rw [hnew]; exact hr.bulk, ?_, ?_, ?_, ?_⟩⟩
  · intro k hk hk'
    by_cases he : k ≤ i
    · rw [hold k he]
      exact h.real k hk he
    · have : k = i + 1 := by omega
      subst k
      rw [hnew]
      exact hr.real
  · intro k hk hk'
    by_cases he : k ≤ i
    · rw [hold k he]
      exact h.valid k hk he
    · have : k = i + 1 := by omega
      subst k
      rw [hnew]
      exact hr.valid
  · intro k hk hk'
    by_cases he : k ≤ i
    · rw [hold k he]
      exact h.observed k hk he
    · have : k = i + 1 := by omega
      subst k
      rw [hnew]
      intro q
      have heq := hr.observed q
      change out.strength = _ at hb'
      rw [hb', Complex.ofReal_re, hv] at heq
      exact heq
  · intro k hk hk'
    by_cases he : k < i
    · rw [hold k he.le, hold (k + 1) (by omega)]
      exact h.step k hk he
    · have : k = i := by omega
      subst k
      rw [hold i le_rfl, hnew]
      exact ⟨rfl, hb'⟩

end SigmaModel.CountRunRecursionAux.RunContext

