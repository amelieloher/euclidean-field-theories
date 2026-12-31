module

public import YMFlow.M2.Proofs.FixedField.S3.Phi

/-!
# l.fixedfield, helper: the torus and `ℤ⁴` near a link

On the torus of side `L_f = bL_c`: `Q_{p f}(U) = Q_f(periodic U)` (`qLocal_proj`; the translates by `L_fℤ⁴`
of a periodic field are equal), the tree of the torus is the projection of the tree of `ℤ⁴`
(`inTreeT_proj`), so free links project to free links (`projF`), and the projection is injective on sets
of diameter less than the side (`proj_inj`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.FixedField.S4

open YMFlow

variable {N : ℕ} {ε : ℝ}

theorem intCast_zmod_eq {L : ℕ+} {x y : ℤ} (h : (L : ℤ) ∣ x - y) : ((x : ZMod L) = (y : ZMod L)) :=
  ((ZMod.intCast_eq_intCast_iff_dvd_sub y x L).2 h).symm

theorem proj_add_dvd {L : ℕ+} (x c c' : Pt ℤ) (h : ∀ i, (L : ℤ) ∣ c i - c' i) :
    proj L (x + c) = proj L (x + c') := by
  funext i
  simp only [proj, Pi.add_apply]
  exact intCast_zmod_eq (by have := h i; simpa [add_sub_add_left_eq_sub] using this)

/-- The coarse translate of the representative and of the link itself agree on periodic fields. -/
theorem translate_periodic {G : Type} {Lc Lf : ℕ+} (b : ℕ) (hL : (Lf : ℕ) = b * Lc) (U : Field (Torus Lf) G)
    (y : Pt ℤ) :
    translate (coarseZ b (liftPt (proj Lc y))) (periodic Lf U) = translate (coarseZ b y) (periodic Lf U) := by
  funext e
  simp only [translate, periodic, projLink]
  congr 2
  refine proj_add_dvd _ _ _ fun i => ?_
  simp only [coarseZ, liftPt, proj]
  rw [ZMod.val_intCast, ← mul_sub]
  have hLc : ((Lf : ℕ) : ℤ) = (b : ℤ) * ((Lc : ℕ) : ℤ) := by exact_mod_cast hL
  have hd : ((Lc : ℕ) : ℤ) ∣ y i % ((Lc : ℕ) : ℤ) - y i := by
    rw [Int.emod_def]; exact ⟨-(y i / ((Lc : ℕ) : ℤ)), by ring⟩
  obtain ⟨k, hk⟩ := hd
  refine ⟨k, ?_⟩
  rw [hk, show ((Lf : ℕ+) : ℤ) = ((Lf : ℕ) : ℤ) from rfl, hLc]
  ring

/-- `Q` on the torus at a projected link is `Q` on `ℤ⁴` of the periodic field. -/
theorem qLocal_proj (K : Construction N ε) {Lc Lf : ℕ+} (hL : (Lf : ℕ) = K.b * Lc) (U : Field (Torus Lf) (SU N))
    (f : Link ℤ) :
    K.qLocal U (projLink Lc f) = K.q f.2 (translate (coarseZ K.b f.1) (periodic Lf U)) := by
  unfold Construction.qLocal
  rw [show (projLink Lc f).1 = proj Lc f.1 from rfl, translate_periodic K.b hL U f.1]
  rfl

/-- The tree of the torus is the projection of the tree of `ℤ⁴`. -/
theorem inTreeT_proj (b : ℕ) {L : ℕ+} (hb : (b : ℤ) ∣ (L : ℤ)) (e : Link ℤ) :
    inTreeT b (projLink L e) ↔ inTree b e := by
  unfold inTreeT inTree liftLink
  have hm : ∀ i, liftPt (projLink L e).1 i % (b : ℤ) = e.1 i % (b : ℤ) := fun i => by
    simp only [liftPt, projLink, proj]
    rw [ZMod.val_intCast]
    exact Int.emod_emod_of_dvd _ hb
  simp only [hm]
  rfl

/-- The free links of `ℤ⁴` project to free links of the torus. -/
def projF {b : ℕ} {L : ℕ+} (hb : (b : ℤ) ∣ (L : ℤ)) (p : FreeLinkZ b N) : FreeLinkT b L N :=
  ⟨(projLink L p.1.1, p.1.2), fun h => p.2 ((inTreeT_proj b hb p.1.1).1 h)⟩

theorem projF_fst {b : ℕ} {L : ℕ+} (hb : (b : ℤ) ∣ (L : ℤ)) (p : FreeLinkZ b N) :
    (projF hb p).1 = (projLink L p.1.1, p.1.2) := rfl

/-- Two integers which are congruent modulo `L` and closer than `L` are equal. -/
theorem int_eq_of_cast {L : ℕ+} {x y : ℤ} (h : (x : ZMod L) = (y : ZMod L)) (hd : |x - y| < (L : ℤ)) : x = y := by
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h
  obtain ⟨k, hk⟩ := h
  have hL : (0 : ℤ) < (L : ℤ) := by exact_mod_cast L.pos
  rcases lt_trichotomy k 0 with hk0 | hk0 | hk0
  · have : (L : ℤ) ≤ |x - y| := by
      rw [abs_sub_comm, hk, abs_mul, abs_of_pos hL]
      have : (1 : ℤ) ≤ |k| := Int.one_le_abs (ne_of_lt hk0)
      nlinarith
    linarith
  · rw [hk0, mul_zero] at hk; linarith
  · have : (L : ℤ) ≤ |x - y| := by
      rw [abs_sub_comm, hk, abs_mul, abs_of_pos hL]
      have : (1 : ℤ) ≤ |k| := Int.one_le_abs (ne_of_gt hk0)
      nlinarith
    linarith

/-- The projection of links is injective on links whose base points are closer than the side. -/
theorem projLink_inj {L : ℕ+} {e e' : Link ℤ} (h : projLink L e = projLink L e')
    (hd : ∀ i, |e.1 i - e'.1 i| < (L : ℤ)) : e = e' := by
  have h1 : proj L e.1 = proj L e'.1 := congrArg Prod.fst h
  have h2 : (projLink L e).2 = (projLink L e').2 := congrArg Prod.snd h
  refine Prod.ext (funext fun i => int_eq_of_cast (congrFun h1 i) (hd i)) h2

end YMFlow.M2.Proofs.FixedField.S4
