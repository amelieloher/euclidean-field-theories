module

public import SigmaModel.Defs.Tilt.Profile
public import SigmaModel.Proofs.Cal.ScalarLong.Average

/-!
# Arithmetic descendants of a profile site, for `TiltDegreeDescent` (P2:L5418)

On the reference grids the descendants at paper level `l` of the site `L^j x + a` of paper
level `j ≤ l` are the sites `L^l x + K a + e` with `K = L^(l-j)` and `e ∈ [0,K)²`. The offsets
`K a + e` do not depend on the anchor `x`. So the profile at level `j` is the arithmetic average
of the profiles at level `l` over `e`.
-/

public section

open SigmaModel.Compact SigmaModel.Tilt SigmaModel.Cal

namespace SigmaModel.TiltDegreeDescent

/-- The offset of the descendant `e` of the offset `a`, at ratio of sides `K`. -/
@[expose] def shift (K : ℕ) (a : Site 0 0) (e : Fin K × Fin K) : Site 0 0 :=
  ((K : ZMod 0) * a.1 + (e.1.val : ZMod 0), (K : ZMod 0) * a.2 + (e.2.val : ZMod 0))

/-- The parent of `K u + e` on a torus of side `R K` is `u`. -/
private theorem quotient_cast {R K f : ℕ} [NeZero f] (hf : f = R * K) (u : ℤ) {e : ℕ}
    (he : e < K) :
    (((((K : ℤ) * u + e : ℤ) : ZMod f).val / K : ℕ) : ZMod R) = (u : ZMod R) := by
  have hf0 : f ≠ 0 := NeZero.ne f
  have hR : 0 < R := Nat.pos_of_ne_zero fun h => hf0 (by rw [hf, h, zero_mul])
  have hK : (0 : ℤ) < K := by exact_mod_cast (Nat.zero_le e).trans_lt he
  have hR' : (0 : ℤ) < R := by exact_mod_cast hR
  have he' : (e : ℤ) < K := by exact_mod_cast he
  have h0 : 0 ≤ u % (R : ℤ) := Int.emod_nonneg _ hR'.ne'
  have h1 : u % (R : ℤ) < R := Int.emod_lt_of_pos _ hR'
  have hmod : ((K : ℤ) * u + e) % (f : ℤ) = (K : ℤ) * (u % R) + e := by
    have h2 : (K : ℤ) * u + e = ((K : ℤ) * (u % R) + e) + (f : ℤ) * (u / R) := by
      have := Int.emod_add_mul_ediv u R
      rw [hf]
      push_cast
      linear_combination -(K : ℤ) * this
    rw [h2, Int.add_mul_emod_self_left]
    refine Int.emod_eq_of_lt (by positivity) ?_
    have h3 : (K : ℤ) * (u % R + 1) ≤ (K : ℤ) * R :=
      mul_le_mul_of_nonneg_left (by omega) hK.le
    rw [hf]
    push_cast
    linarith
  have hv : ((((((K : ℤ) * u + e : ℤ) : ZMod f).val / K : ℕ)) : ℤ) = u % R := by
    rw [Int.natCast_ediv, ZMod.val_intCast, hmod, add_comm, Int.add_mul_ediv_left _ _ hK.ne',
      Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) he', zero_add]
  rw [← Int.cast_natCast, hv, ZMod.intCast_mod]

private theorem placed_coord {L j l f : ℕ} (hjl : j ≤ l) (v e : ℕ) (a : ZMod 0) :
    ((L ^ l * v : ℕ) : ZMod f) +
        ((((L ^ (l - j) : ℕ) : ZMod 0) * a + (e : ZMod 0)).valMinAbs : ZMod f) =
      (((L ^ (l - j) : ℕ) : ℤ) * (((L ^ j * v : ℕ) : ℤ) + a.valMinAbs) + (e : ℤ) : ℤ) := by
  have hp : L ^ l = L ^ (l - j) * L ^ j := by rw [← pow_add, Nat.sub_add_cancel hjl]
  have key : ∀ b : ℤ, ((L ^ l * v : ℕ) : ZMod f) +
        ((((L ^ (l - j) : ℕ) : ℤ) * b + (e : ℤ) : ℤ) : ZMod f) =
      (((L ^ (l - j) : ℕ) : ℤ) * (((L ^ j * v : ℕ) : ℤ) + b) + (e : ℤ) : ℤ) := by
    intro b
    rw [hp]
    push_cast
    ring
  rw [ZMod.valMinAbs_def_zero, ZMod.valMinAbs_def_zero]
  exact key a

variable {s : Schedule} {hs : s.Valid}

private theorem side_ratio {j l : ℕ} (hjl : j ≤ l) (hl : l ≤ s.J) :
    s.sideAt true (levelAt s l hl).val =
      s.sideAt true (levelAt s j (hjl.trans hl)).val * s.L ^ (l - j) := by
  have h := CalScalarLong.sideAt_true_mul s (i := s.J - l) (j := s.J - j) (by omega) (by omega)
  rwa [show s.J - j - (s.J - l) = l - j by omega] at h

/-- The sites `L^l x + K a + e` lie below `L^j x + a`. -/
private theorem ancestor_shift (hs : s.Valid) {j l : ℕ} (hjl : j ≤ l) (hl : l ≤ s.J)
    (x : s.LevelSite true (Fin.last s.J)) (a : Site 0 0)
    (e : Fin (s.L ^ (l - j)) × Fin (s.L ^ (l - j))) :
    Cal.ancestor s true (levelAt s l hl) (levelAt s j (hjl.trans hl))
        (placed s.L l x (shift (s.L ^ (l - j)) a e)) =
      placed s.L j x a := by
  have _ := s.levelNeZero hs true (levelAt s l hl)
  have hij : levelAt s l hl ≤ levelAt s j (hjl.trans hl) := by
    change s.J - l ≤ s.J - j
    omega
  have hd : (levelAt s j (hjl.trans hl)).val - (levelAt s l hl).val = l - j := by
    change s.J - j - (s.J - l) = l - j
    omega
  have hf := side_ratio (s := s) hjl hl
  rw [CalScalarLong.ancestor_true hij, hd]
  have key : ∀ (v : ℕ) (c : ZMod 0) (t : Fin (s.L ^ (l - j))),
      (((((s.L ^ l * v : ℕ) : ZMod (s.sideAt true (levelAt s l hl).val)) +
        ((((s.L ^ (l - j) : ℕ) : ZMod 0) * c + (t.val : ZMod 0)).valMinAbs :
          ZMod (s.sideAt true (levelAt s l hl).val))).val / s.L ^ (l - j) : ℕ) :
          ZMod (s.sideAt true (levelAt s j (hjl.trans hl)).val)) =
        ((s.L ^ j * v : ℕ) : ZMod (s.sideAt true (levelAt s j (hjl.trans hl)).val)) +
          (c.valMinAbs : ZMod (s.sideAt true (levelAt s j (hjl.trans hl)).val)) := by
    intro v c t
    rw [placed_coord hjl, quotient_cast hf _ t.isLt, Int.cast_add, Int.cast_natCast]
  exact Prod.ext (key x.1.val a.1 e.1) (key x.2.val a.2 e.2)

/-- Different `e` give different descendants. -/
private theorem injective_shift (hs : s.Valid) {j l : ℕ} (hjl : j ≤ l) (hl : l ≤ s.J)
    (x : s.LevelSite true (Fin.last s.J)) (a : Site 0 0) :
    Function.Injective fun e : Fin (s.L ^ (l - j)) × Fin (s.L ^ (l - j)) =>
      (placed s.L l x (shift (s.L ^ (l - j)) a e) :
        s.LevelSite true (levelAt s l hl)) := by
  have _ := s.levelNeZero hs true (levelAt s l hl)
  have _ := s.levelNeZero hs true (levelAt s j (hjl.trans hl))
  have hK : s.L ^ (l - j) ≤ s.sideAt true (levelAt s l hl).val := by
    rw [side_ratio hjl hl]
    exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (NeZero.ne _))
  have key : ∀ (v : ℕ) (c : ZMod 0) (t t' : Fin (s.L ^ (l - j))),
      ((s.L ^ l * v : ℕ) : ZMod (s.sideAt true (levelAt s l hl).val)) +
        ((((s.L ^ (l - j) : ℕ) : ZMod 0) * c + (t.val : ZMod 0)).valMinAbs :
          ZMod (s.sideAt true (levelAt s l hl).val)) =
      ((s.L ^ l * v : ℕ) : ZMod (s.sideAt true (levelAt s l hl).val)) +
        ((((s.L ^ (l - j) : ℕ) : ZMod 0) * c + (t'.val : ZMod 0)).valMinAbs :
          ZMod (s.sideAt true (levelAt s l hl).val)) → t = t' := by
    intro v c t t' h
    rw [placed_coord hjl, placed_coord hjl] at h
    push_cast at h
    have h' := congrArg ZMod.val (add_left_cancel h)
    rw [ZMod.val_natCast_of_lt (t.isLt.trans_le hK),
      ZMod.val_natCast_of_lt (t'.isLt.trans_le hK)] at h'
    exact Fin.ext h'
  intro e e' h
  exact Prod.ext (key _ _ _ _ (congrArg Prod.fst h)) (key _ _ _ _ (congrArg Prod.snd h))

/-- The descendants of a profile site. -/
private theorem descendants_placed (hs : s.Valid) {j l : ℕ} (hjl : j ≤ l) (hl : l ≤ s.J)
    (x : s.LevelSite true (Fin.last s.J)) (a : Site 0 0) :
    descendants s hs true (levelAt s l hl) (levelAt s j (hjl.trans hl))
        {placed s.L j x a} =
      Finset.univ.image fun e : Fin (s.L ^ (l - j)) × Fin (s.L ^ (l - j)) =>
        (placed s.L l x (shift (s.L ^ (l - j)) a e) :
          s.LevelSite true (levelAt s l hl)) := by
  have _ := s.levelNeZero hs true (levelAt s l hl)
  have hij : levelAt s l hl ≤ levelAt s j (hjl.trans hl) := by
    change s.J - l ≤ s.J - j
    omega
  have hd : (levelAt s j (hjl.trans hl)).val - (levelAt s l hl).val = l - j := by
    change s.J - j - (s.J - l) = l - j
    omega
  symm
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro y hy
    obtain ⟨e, -, rfl⟩ := Finset.mem_image.mp hy
    simp only [descendants, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ancestor_shift hs hjl hl x a e
  · rw [CalScalarLong.card_descendants hij, hd,
      Finset.card_image_of_injective _ (injective_shift hs hjl hl x a), Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin, sq]

/-- The profile at level `j` is the average of the profile at level `l` over the
descendants. -/
theorem runProfile_descent (hs : s.Valid) {j l : ℕ} (hjl : j ≤ l) (hl : l ≤ s.J)
    (A : Finset (Site 0 0)) (x : s.LevelSite true (Fin.last s.J)) (z : Cal.Run s true)
    (c : A × Fin s.n) :
    runProfile hs j (hjl.trans hl) A x z c =
      (((s.L ^ (l - j) : ℕ) : ℝ) ^ 2)⁻¹ *
        ∑ e : Fin (s.L ^ (l - j)) × Fin (s.L ^ (l - j)),
          z.X hs (levelAt s l hl) (placed s.L l x (shift (s.L ^ (l - j)) c.1.val e)) c.2 := by
  have _ := s.levelNeZero hs true (levelAt s l hl)
  have hij : levelAt s l hl ≤ levelAt s j (hjl.trans hl) := by
    change s.J - l ≤ s.J - j
    omega
  have hd : (levelAt s j (hjl.trans hl)).val - (levelAt s l hl).val = l - j := by
    change s.J - j - (s.J - l) = l - j
    omega
  have h : z.X hs (levelAt s j (hjl.trans hl)) (placed s.L j x c.1.val) =
      (((s.L ^ (l - j) : ℕ) : ℝ) ^ 2)⁻¹ •
        ∑ e : Fin (s.L ^ (l - j)) × Fin (s.L ^ (l - j)),
          z.X hs (levelAt s l hl) (placed s.L l x (shift (s.L ^ (l - j)) c.1.val e)) := by
    unfold Cal.Run.X
    rw [CalScalarLong.average_trans (w := levelAt s l hl) (Fin.zero_le _) hij]
    conv_lhs => unfold Cal.average
    dsimp only
    rw [CalScalarLong.card_descendants hij, hd, descendants_placed hs hjl hl,
      Finset.sum_image (injective_shift hs hjl hl x c.1.val).injOn, ← Finset.smul_sum,
      smul_comm, Nat.cast_pow]
    rfl
  change (z.X hs (levelAt s j (hjl.trans hl)) (placed s.L j x c.1.val)) c.2 = _
  rw [h, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply]

end SigmaModel.TiltDegreeDescent
