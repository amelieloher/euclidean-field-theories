module

public import SigmaModel.Statements.Count.Continuity
public import SigmaModel.Proofs.Count.Approximation.Mask
public import SigmaModel.Proofs.Count.Approximation.Geometry
public import SigmaModel.Proofs.Obs.Loads.LoadSize
public import SigmaModel.Proofs.Obs.Loads.SmallSupport
public import SigmaModel.Proofs.Count.Contract.AdmittedNorm

/-! # CountContinuityTruncate (L7062)
Cut by cardinality using the load-size bound, with the same mask on the plane
and on every projected support. Small supports preserve cardinality. -/

public section

open scoped ENNReal

namespace SigmaModel
namespace CountApprox

variable {n : ℕ} {G : Type} [AddCommGroup G]

private noncomputable def cut (keep : ℕ → Prop) (e : CountRemainder n G) :
    CountRemainder n G :=
  ⟨maskSmooth (fun P => keep P.card) e.bulkSmooth,
    maskCover (fun P => keep P.card) e.bulkCover,
    maskSmooth (fun P => keep P.card) e.foldedSmooth,
    maskCover (fun P => keep P.card) e.foldedCover,
    maskSmooth (fun P => keep P.card) e.periodSmooth,
    maskCover (fun P => keep P.card) e.periodCover⟩

omit [AddCommGroup G] in
private theorem sub_maskSmooth (keep : Finset G → Prop) (F : TermFamily ℂ n G) :
    F - maskSmooth keep F = maskSmooth (fun P => ¬keep P) F := by
  classical
  funext o P E q
  by_cases h : keep P <;> simp [maskSmooth, h]

omit [AddCommGroup G] in
private theorem sub_maskCover (keep : Finset G → Prop) (K : WeightFamily ℂ n G) :
    K - maskCover keep K = maskCover (fun P => ¬keep P) K := by
  classical
  funext P E q
  by_cases h : keep P <;> simp [maskCover, h]

omit [AddCommGroup G] in
private theorem sub_cut (keep : ℕ → Prop) (e : CountRemainder n G) :
    e - cut keep e = cut (fun k => ¬keep k) e := by
  change CountRemainder.mk (_ - _) (_ - _) (_ - _) (_ - _) (_ - _) (_ - _) = _
  simp only [cut, sub_maskSmooth, sub_maskCover]

omit [AddCommGroup G] in
private theorem cut_bulk_regular {keep : ℕ → Prop} {e : CountRemainder n G}
    {sym : Finset (Bool × Bool × Bool)} {r M : ℕ} {u p p' δ ω c : ℝ}
    (h : e.bulk.IsRegular sym r M u p δ ω) (hc : 0 ≤ c)
    (hw : ∀ P : Finset Lattice, keep P.card →
      Real.exp (p' * Periods.plane.load M P) ≤ c * Real.exp (p * Periods.plane.load M P)) :
    (cut keep e).bulk.IsRegular sym r M u p' (c * δ) (c * ω) := by
  classical
  refine ⟨maskSmooth_regular h.smooth hc hw, maskCover_regular h.cover hc hw, ?_, ?_, ?_⟩
  · intro a o P X q
    have hcard : (P.image (· + a)).card = P.card :=
      Finset.card_image_of_injective _ (add_left_injective a)
    have hh := h.translate a o P X q
    by_cases hk : keep P.card
    · simpa only [CountRemainder.bulk, cut, maskSmooth, maskCover, hcard, hk, ite_true]
        using hh
    · simp only [CountRemainder.bulk, cut, maskSmooth, maskCover, hcard, hk, ite_false,
        Pi.zero_apply, and_self]
  · intro g hg o P X q
    have hcard : (P.image (symMap g)).card = P.card :=
      Finset.card_image_of_injective _ (symMap_injective g)
    have hh := h.square g hg o P X q
    by_cases hk : keep P.card
    · simpa [CountRemainder.bulk, cut, maskSmooth, maskCover, hcard, hk] using hh
    · simp [CountRemainder.bulk, cut, maskSmooth, maskCover, hcard, hk]
  · intro o P X e₀ v hframe
    by_cases hk : keep P.card
    · simpa [CountRemainder.bulk, cut, maskSmooth, hk] using h.affine o P X e₀ v hframe
    · simp [CountRemainder.bulk, cut, maskSmooth, hk]

private theorem cut_agrees {U : Periods G} {w : ℝ} {keep : ℕ → Prop}
    {e : CountRemainder n G} (h : e.bulk.Agrees U w e.smooth e.cover)
    (hi : ∀ P : Finset Lattice, IsSmallSet w P → Set.InjOn U.proj (P : Set Lattice)) :
    (cut keep e).bulk.Agrees U w (cut keep e).smooth (cut keep e).cover := by
  classical
  intro P E hP hE q
  have hcard : (P.image U.proj).card = P.card := Finset.card_image_of_injOn (hi P hP)
  have hh := h P E hP hE q
  by_cases hk : keep P.card
  · simpa [CountRemainder.bulk, CountRemainder.smooth, CountRemainder.cover, cut,
      maskSmooth, maskCover, hcard, hk] using hh
  · simp [CountRemainder.bulk, CountRemainder.smooth, CountRemainder.cover, cut,
      maskSmooth, maskCover, hcard, hk]

private theorem cut_admissible {U : Periods G} {w : ℝ} {keep : ℕ → Prop}
    {e : CountRemainder n G} {sym : Finset (Bool × Bool × Bool)}
    {s : StepScales n} {i : ℕ} {p p' B c : ℝ}
    (h : e.Admitted U sym s i 8 p B w) (hc : 0 ≤ c)
    (hw : ∀ (J : Type) [AddCommGroup J] (T : Periods J) (P : Finset J), keep P.card →
      Real.exp (p' * T.load (s.M i) P) ≤ c * Real.exp (p * T.load (s.M i) P))
    (hi : ∀ P : Finset Lattice, IsSmallSet w P → Set.InjOn U.proj (P : Set Lattice)) :
    (cut keep e).Admitted U sym s i 8 p' (c * B) w := by
  change e.IsAdmissible U sym 8 (s.M i) (s.u i) p (B * s.δ i) (B * s.ω i) w at h
  obtain ⟨hb, hf, hp, hfc, hpc, ha⟩ := h
  unfold CountRemainder.Admitted CountRemainder.IsAdmissible
  rw [mul_assoc c B (s.δ i), mul_assoc c B (s.ω i)]
  exact ⟨cut_bulk_regular hb hc (hw Lattice Periods.plane),
    maskSmooth_regular hf hc (hw G U), maskSmooth_regular hp hc (hw G U),
    maskCover_regular hfc hc (hw G U), maskCover_regular hpc hc (hw G U),
    cut_agrees ha hi⟩

omit [AddCommGroup G] in
private theorem cut_finite_smooth (e : CountRemainder n G) {sym r M u p δ ω}
    (h : e.bulk.IsRegular sym r M u p δ ω) (k : ℕ) (o : Lattice) :
    {a : Finset Lattice × Finset (EdgeOf Lattice) |
      (cut (· ≤ k) e).bulkSmooth o a.1 a.2 ≠ 0}.Finite := by
  classical
  refine (finite_anchored_keys Periods.plane o k).subset ?_
  intro a ha
  change maskSmooth (fun P => P.card ≤ k) e.bulkSmooth o a.1 a.2 ≠ 0 at ha
  have hk : a.1.card ≤ k := by
    by_contra hn
    simp [maskSmooth, hn] at ha
  have hs := h.smooth.supp o a.1 a.2 (by simpa [CountRemainder.bulk, maskSmooth, hk] using ha)
  exact ⟨hs.2.1 hs.1, hs.2.2, hk, hs.2.1⟩

omit [AddCommGroup G] in
private theorem cut_finite_cover (e : CountRemainder n G) {sym r M u p δ ω}
    (h : e.bulk.IsRegular sym r M u p δ ω) (k : ℕ) (x : Lattice) :
    {a : Finset Lattice × Finset (EdgeOf Lattice) |
      x ∈ a.1 ∧ (cut (· ≤ k) e).bulkCover a.1 a.2 ≠ 0}.Finite := by
  classical
  refine (finite_anchored_keys Periods.plane x k).subset ?_
  intro a ha
  obtain ⟨hx, hne⟩ := ha
  change maskCover (fun P => P.card ≤ k) e.bulkCover a.1 a.2 ≠ 0 at hne
  have hk : a.1.card ≤ k := by
    by_contra hn
    simp [maskCover, hn] at hne
  have hne' : e.bulkCover a.1 a.2 ≠ 0 := by simpa [maskCover, hk] using hne
  have hex : ∃ q, e.bulkCover a.1 a.2 q ≠ 0 := by
    by_contra! hzero
    exact hne' (funext hzero)
  obtain ⟨q, hq⟩ := hex
  have hs := h.cover.active a.1 a.2 q hq
  exact ⟨hx, hs.2.2.1, hk, hs.2.1⟩

end CountApprox

open CountApprox

theorem CountContinuityTruncate.proof : CountContinuityTruncate.Stmt := by
  intro n G _ _ U s i sym B w hB hw hU hδ hω e he l
  classical
  have hM : 1 ≤ s.M i := he.1.smooth.scale_pos
  obtain ⟨C, hC, hsize⟩ := LoadSize.proof
  let k := ⌈C * (s.M i : ℝ) ^ 2 * l⌉₊
  have hi := (SmallSupport.proof G U w (s.M i) hM hU hw).2.1
  have hlarge (J : Type) [AddCommGroup J] (T : Periods J) (P : Finset J)
      (hP : ¬ P.card ≤ k) : l < T.load (s.M i) P := by
    by_contra! hn
    apply hP
    exact_mod_cast (show (P.card : ℝ) ≤ k from
      (hsize J T (s.M i) P hM).2.2.2.1.trans
        ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn) (by positivity)).trans
          (Nat.le_ceil _)))
  let e' := cut (· ≤ k) e
  have he' : e'.Admitted U sym s i 8 64 B w := by
    simpa [e'] using cut_admissible (keep := (· ≤ k)) (p' := 64) he
      (c := 1) (by norm_num) (fun J _ T P _ => by simp) hi
  have htail : (e - e').Admitted U sym s i 8 32 (B * Real.exp (-32 * (l : ℝ))) w := by
    change (e - cut (· ≤ k) e).Admitted U sym s i 8 32 _ w
    rw [sub_cut, mul_comm B]
    apply cut_admissible he (Real.exp_nonneg _) _ hi
    intro J _ T P hP
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hh : (l : ℝ) ≤ T.load (s.M i) P := Nat.cast_le.mpr (hlarge J T P hP).le
    linarith
  refine ⟨e', he', ?_, cut_finite_smooth e he.1 k, cut_finite_cover e he.1 k⟩
  exact CountAdmittedNorm.proof U s i 8 7 32 32 _ w sym _ hδ hω (by decide) le_rfl htail

end SigmaModel
