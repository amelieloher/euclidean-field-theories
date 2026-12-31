module

public import SigmaModel.Proofs.Stiff.GluedFineMatch.Lift
public import SigmaModel.Statements.Stiff.MatchedParts
import SigmaModel.Proofs.Stiff.GraphGrowth.Blocks
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# `GluedFineMatch` (P2:L973–978, L2764–2770)

The fine sites of `F` are matched with their images under the lift `P.fine`. On an axis the
displacement `x' - sign * x` of the lift is invariant under short moves near the changed set
(`shift_path`), since the fine lift moves offsets by the signs of the match and neither side
crosses a cut. The blocks of `B₀` are connected, so the displacement is one constant for all
sites over `B₀` (`shift_const`), and then also for all fine sites within `L s / 4` of `F`.
On an axis where the match of blocks is the identity the displacement vanishes.
-/

public section

namespace SigmaModel

open SigmaModel.Compact SigmaModel.FineMatch

namespace GluedFineMatch

/-- The coordinate of a site along the axis `j`. -/
private abbrev cx {R : ℕ} (x : Site R R) (j : Fin 2) : ZMod R := ![x.1, x.2] j

/-- Two displacements agree: in the target torus, and as integers within one grid. -/
private def Agree (same : Bool) (R : ℕ) (a b : ℤ) : Prop :=
  (a : ZMod R) = (b : ZMod R) ∧ (same = true → a = b)

private theorem Agree.refl (same : Bool) (R : ℕ) (a : ℤ) : Agree same R a a :=
  ⟨rfl, fun _ => rfl⟩

private theorem Agree.trans {same : Bool} {R : ℕ} {a b c : ℤ} (h : Agree same R a b)
    (h' : Agree same R b c) : Agree same R a c :=
  ⟨h.1.trans h'.1, fun e => (h.2 e).trans (h'.2 e)⟩

private theorem cx_add_offs {R : ℕ} (x : Site R R) (v : ℤ × ℤ) (j : Fin 2) :
    cx (x + offs R v) j = cx x j + ((![v.1, v.2] j : ℤ) : ZMod R) := by
  fin_cases j <;> simp [cx, offs]

private theorem turn_axis (σ : Fin 2 → ℤ) (v : ℤ × ℤ) (j : Fin 2) :
    ![(turn σ v).1, (turn σ v).2] j = σ j * ![v.1, v.2] j := by
  fin_cases j <;> simp [turn]

private theorem natAbs_axis_le (v : ℤ × ℤ) (j : Fin 2) :
    (![v.1, v.2] j).natAbs ≤ v.1.natAbs + v.2.natAbs := by
  fin_cases j <;> simp

/-- Whether a difference is zero or one in absolute value can be read in any large torus. -/
private theorem natAbs_small_iff {M k : ℕ} [NeZero M] (d : ℤ) (hd : d.natAbs + 2 ≤ M)
    (hk : k ≤ 1) : ((d : ZMod M).valMinAbs).natAbs = k ↔ d.natAbs = k := by
  constructor
  · intro h
    have hdvd : (M : ℤ) ∣ d - (d : ZMod M).valMinAbs := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp
    have h0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdvd (by rw [Int.natAbs_natCast]; omega)
    omega
  · intro h
    rw [natAbs_valMinAbs_intCast d (by omega), h]

private theorem axis_adj {R R' k : ℕ} [NeZero R] [NeZero R'] (d : ℤ)
    (h : R = R' ∨ (R ≤ R' ∧ d.natAbs + 2 ≤ R)) (hk : k ≤ 1) :
    ((d : ZMod R').valMinAbs).natAbs = k ↔ ((d : ZMod R).valMinAbs).natAbs = k := by
  rcases h with rfl | ⟨hle, hd⟩
  · exact Iff.rfl
  · rw [natAbs_small_iff d (by omega) hk, natAbs_small_iff d hd hk]

/-- A map of fine sites with coordinates `sign * x + shift` keeps adjacency, between equal tori,
or into a larger torus for sites away from the cut. -/
private theorem adj_iff {R R' : ℕ} [NeZero R] [NeZero R'] {x z : Site R R} {x' z' : Site R' R'}
    {σ c : Fin 2 → ℤ} (hσ : ∀ j, σ j = 1 ∨ σ j = -1)
    (hx : ∀ j, cx x' j = ((σ j * ((cx x j).val : ℤ) + c j : ℤ) : ZMod R'))
    (hz : ∀ j, cx z' j = ((σ j * ((cx z j).val : ℤ) + c j : ℤ) : ZMod R'))
    (h : R = R' ∨ (R ≤ R' ∧ ∀ j, (1 ≤ (cx x j).val ∧ (cx x j).val + 2 ≤ R) ∧
      (1 ≤ (cx z j).val ∧ (cx z j).val + 2 ≤ R))) :
    siteDist x' z' = 1 ↔ siteDist x z = 1 := by
  have key (j : Fin 2) (k : ℕ) (hk : k ≤ 1) :
      ((cx x' j - cx z' j).valMinAbs).natAbs = k ↔
        ((cx x j - cx z j).valMinAbs).natAbs = k := by
    let d : ℤ := ((cx x j).val : ℤ) - (cx z j).val
    have h1 : cx x j - cx z j = (d : ZMod R) := by simp [d]
    have h2 : cx x' j - cx z' j = ((σ j * d : ℤ) : ZMod R') := by
      rw [hx j, hz j, ← Int.cast_sub]
      congr 1
      simp only [d]
      ring
    have h3 : ((((σ j * d : ℤ) : ZMod R')).valMinAbs).natAbs =
        (((d : ZMod R')).valMinAbs).natAbs := by
      rcases hσ j with h | h <;> simp [h, ZMod.natAbs_valMinAbs_neg]
    rw [h1, h2, h3]
    refine axis_adj d (h.imp_right fun h => ⟨h.1, ?_⟩) hk
    have := h.2 j
    omega
  have h00 := key 0 0 (by omega)
  have h01 := key 0 1 le_rfl
  have h10 := key 1 0 (by omega)
  have h11 := key 1 1 le_rfl
  simp only [cx, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    at h00 h01 h10 h11
  unfold siteDist
  omega

section Lift

variable {g g' : Grid} {A : Finset g.Y} {A' : Finset g'.Y} {s : ℕ} {m : Match A A' s}
  (P : RulePatchMap g.index id g'.index id m)

/-- The fine sites on which the lift is defined. -/
private abbrev Dom (g : Grid) (A : Finset g.Y) (s : ℕ) :=
  {x : g.X // g.index x ∈ neighbourhood A s}

/-- The displacement of the lift on the axis `j`. -/
private def disp (j : Fin 2) (y : Dom g A s) : ℤ :=
  ((cx (P.fine y).val j).val : ℤ) - m.sign j * ((cx y.val j).val : ℤ)

/-- The match of blocks moves the axis `j`. -/
private abbrev Moved (m : Match A A' s) (j : Fin 2) : Prop :=
  m.sameGrid = false ∨ m.sign j ≠ 1 ∨ m.shift j ≠ 0

private theorem moved_far (hg : g.Legal) {y : Dom g A s}
    (hy : g.index y.val ∈ neighbourhood A (s / 4)) {j : Fin 2} (h : Moved m j) :
    Far (g.L * (s - s / 4 + 1)) (cx y.val j) :=
  far_of_margin hg (Nat.div_le_self _ _) j (fun a ha => m.margin a ha j h) hy

private theorem target_far (hg' : g'.Legal) {y : Dom g A s}
    (hy : g.index y.val ∈ neighbourhood A (s / 4)) {j : Fin 2} (hs : m.sameGrid = true)
    (h : m.sign j ≠ 1 ∨ m.shift j ≠ 0) :
    Far (g'.L * (s - s / 4 + 1)) (cx (P.fine y).val j) := by
  refine far_of_margin hg' (Nat.div_le_self _ _) j (fun a ha => m.target_margin a ha j hs h) ?_
  rw [fine_index]
  exact match_nbhd m (Nat.div_le_self _ _) _ hy

/-- On an axis where the match of blocks is the identity, the lift does not move the sites. -/
private theorem unmoved (hg : g.Legal) (hg' : g'.Legal) (hL : g.L = g'.L) (hP : P.GridOffsets)
    (hsame : m.sameGrid = true → g.fine = g'.fine ∧ g.coarse = g'.coarse) (y : Dom g A s)
    {j : Fin 2} (h : ¬Moved m j) :
    (cx (P.fine y).val j).val = (cx y.val j).val ∧ m.sign j = 1 := by
  simp only [Moved, not_or, not_not, Bool.not_eq_false] at h
  obtain ⟨hs, h1, h0⟩ := h
  refine ⟨?_, h1⟩
  have hrem : g.remainder = g'.remainder := by
    unfold Grid.remainder
    rw [(hsame hs).1, hL, (hsame hs).2]
  have hblock : (![(g'.index (P.fine y).val).1.val, (g'.index (P.fine y).val).2.val] j) =
      (![(g.index y.val).1.val, (g.index y.val).2.val] j) := by
    have h := m.coordinate ⟨g.index y.val, y.2⟩ j
    rw [ite_eq_left hs, h1, h0, one_mul, add_zero] at h
    rw [fine_index]
    fin_cases j <;> exact Int.ofNat_inj.mp h
  have ho := hP y j
  have p := CompactMinimumComparison.partition_index g hg y.val j
  have p' := CompactMinimumComparison.partition_index g' hg' (P.fine y).val j
  fin_cases j
  · simp only [cx, Fin.zero_eta, Matrix.cons_val_zero, ite_true] at hblock ho p p' h1 ⊢
    have h := ho.2
    rw [ite_eq_left h1, hblock, ← hL, ← hrem] at h
    rw [hblock, ← hL, ← hrem] at p'
    omega
  · simp only [cx, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_ne_zero,
      ite_false] at hblock ho p p' h1 ⊢
    have h := ho.2
    rw [ite_eq_left h1, hblock, ← hL, ← hrem] at h
    rw [hblock, ← hL, ← hrem] at p'
    omega

/-- The lift moves a short offset from a site near the changed set by the signs of the match. -/
private theorem lift_path (hg : g.Legal) (hg' : g'.Legal) (hP : P.GridOffsets) {k : ℕ}
    (hk : s / 4 + k + 3 ≤ s) {y z : Dom g A s} (hy : g.index y.val ∈ neighbourhood A (s / 4))
    (v : ℤ × ℤ) (hv : v.1.natAbs + v.2.natAbs ≤ g.L * k) (hz : z.val = y.val + offs g.fine v) :
    (P.fine z).val = (P.fine y).val + offs g'.fine (turn m.sign v) := by
  refine fine_apply_path hg hg' hP (t := s / 4 + (k + 2)) (by omega) y (fun w hw => ?_) v hv z hz
  exact near_index hg hy ((siteDist_add_offs_le _ _).trans hw) le_rfl

/-- The displacement is the same at the two ends of a short offset. -/
private theorem shift_path (hg : g.Legal) (hg' : g'.Legal) (hL : g.L = g'.L)
    (hP : P.GridOffsets)
    (hsame : m.sameGrid = true → g.fine = g'.fine ∧ g.coarse = g'.coarse) {k : ℕ}
    (hk : s / 4 + k + 3 ≤ s) {y z : Dom g A s} (hy : g.index y.val ∈ neighbourhood A (s / 4))
    (v : ℤ × ℤ) (hv : v.1.natAbs + v.2.natAbs ≤ g.L * k)
    (hv' : v.1.natAbs + v.2.natAbs ≤ g.L * (s - s / 4 + 1))
    (hz : z.val = y.val + offs g.fine v) (j : Fin 2) :
    Agree m.sameGrid g'.fine (disp P j z) (disp P j y) := by
  have himg := congrArg (fun x => cx x j) (lift_path P hg hg' hP hk hy v hv hz)
  simp only [cx_add_offs, turn_axis] at himg
  by_cases hmv : Moved m j
  · have hval := val_add_far (moved_far hg hy hmv) (v := ![v.1, v.2] j)
      ((natAbs_axis_le v j).trans hv')
    rw [← cx_add_offs, ← hz] at hval
    refine ⟨?_, fun hs => ?_⟩
    · unfold disp
      simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
      rw [himg]
      have hc := congrArg (fun a : ℤ => (a : ZMod g'.fine)) hval
      simp only [Int.cast_natCast, Int.cast_add] at hc
      rw [hc]
      push_cast
      ring
    · have hm : m.sign j ≠ 1 ∨ m.shift j ≠ 0 := by
        rcases hmv with h | h
        · rw [hs] at h
          exact absurd h (by decide)
        · exact h
      have hfar := target_far P hg' hy hs hm
      rw [← hL] at hfar
      have hsv : (m.sign j * ![v.1, v.2] j).natAbs ≤ g.L * (s - s / 4 + 1) := by
        refine le_trans ?_ ((natAbs_axis_le v j).trans hv')
        rcases m.sign_ok j with h | h <;> simp [h]
      have hval' := val_add_far hfar hsv
      rw [← himg] at hval'
      unfold disp
      rw [hval, hval']
      ring
  · have h1 := (unmoved P hg hg' hL hP hsame z hmv).1
    have h2 := unmoved P hg hg' hL hP hsame y hmv
    have h0 : disp P j z = disp P j y := by
      unfold disp
      rw [h1, h2.1, h2.2]
      ring
    rw [h0]
    exact Agree.refl _ _ _

/-- The displacement is one constant over a connected set of blocks near the changed set. -/
private theorem shift_const (hg : g.Legal) (hg' : g'.Legal) (hL : g.L = g'.L)
    (hP : P.GridOffsets)
    (hsame : m.sameGrid = true → g.fine = g'.fine ∧ g.coarse = g'.coarse) (hs : 16 ≤ s)
    {B₀ : Finset g.Y} (hB : B₀ ⊆ neighbourhood A (s / 4)) (hconn : BlockConnected B₀)
    (y z : Dom g A s) (hy : g.index y.val ∈ B₀) (hz : g.index z.val ∈ B₀) (j : Fin 2) :
    Agree m.sameGrid g'.fine (disp P j z) (disp P j y) := by
  have hL2 : 2 ≤ g.L := hg.2.1
  -- sites in the same or in adjacent blocks
  have near (a b : Dom g A s) (ha : g.index a.val ∈ B₀)
      (hab : siteDist (g.index a.val) (g.index b.val) ≤ 1) :
      Agree m.sameGrid g'.fine (disp P j b) (disp P j a) := by
    obtain ⟨v, hv, _, _, he⟩ := exists_offs b.val a.val
    have hd := CompactMinimumComparison.fine_dist_le g hg b.val a.val
    rw [Bg.PathGeometry.dist_comm (g.index b.val)] at hd
    have h8 : v.1.natAbs + v.2.natAbs ≤ g.L * 8 := by
      have := Nat.mul_le_mul_left (g.L + 1) (Nat.add_le_add_right hab 4)
      omega
    have hK : g.L * 8 ≤ g.L * (s - s / 4 + 1) := Nat.mul_le_mul_left _ (by omega)
    exact shift_path P hg hg' hL hP hsame (k := 8) (by omega) (hB ha) v h8 (h8.trans hK) he j
  have chain (Z : g.Y)
      (h : Relation.ReflTransGen (fun U W => W ∈ B₀ ∧ siteDist U W ≤ 1) (g.index y.val) Z) :
      Z ∈ B₀ ∧ ∀ w : Dom g A s, g.index w.val = Z →
        Agree m.sameGrid g'.fine (disp P j w) (disp P j y) := by
    induction h with
    | refl =>
      refine ⟨hy, fun w hw => near y w hy ?_⟩
      rw [hw]
      simp [siteDist]
    | @tail b c _ hbc ih =>
      refine ⟨hbc.1, fun w hw => ?_⟩
      obtain ⟨x, hx⟩ := GluedGraphGrowth.exists_site hg b
      have hxm : g.index x ∈ neighbourhood A s := by
        rw [hx]
        exact nbhd_mono (Nat.div_le_self _ _) (hB ih.1)
      refine (near ⟨x, hxm⟩ w (by rw [hx]; exact ih.1) ?_).trans (ih.2 _ hx)
      change siteDist (g.index x) (g.index w.val) ≤ 1
      rw [hx, hw]
      exact hbc.2
  exact (chain _ (hconn _ hy _ hz)).2 z rfl

/-- The lift is a bijection of the neighbourhoods of `F` and of its image, if it moves the
offsets about the sites of `F` by the signs of the match. -/
private theorem nbhd_equiv (F : Finset g.X) (F' : Finset g'.X) (r : ℕ)
    (hdom : ∀ y ∈ F, g.index y ∈ neighbourhood A s)
    (hF' : ∀ w, w ∈ F' ↔ ∃ y, ∃ hy : y ∈ F, (P.fine ⟨y, hdom y hy⟩).val = w)
    (hx : ∀ x : neighbourhood F r, g.index x.val ∈ neighbourhood A s)
    (hoff : ∀ (y : g.X) (hy : y ∈ F) (x : Dom g A s) (v : ℤ × ℤ),
      v.1.natAbs + v.2.natAbs ≤ r → x.val = y + offs g.fine v →
      (P.fine x).val = (P.fine ⟨y, hdom y hy⟩).val + offs g'.fine (turn m.sign v)) :
    ∃ e : neighbourhood F r ≃ neighbourhood F' r,
      (∀ x, (e x).val = (P.fine ⟨x.val, hx x⟩).val) ∧
        ∀ x, x.val ∈ F ↔ (e x).val ∈ F' := by
  have hlen (v : ℤ × ℤ) :
      (turn m.sign v).1.natAbs + (turn m.sign v).2.natAbs = v.1.natAbs + v.2.natAbs := by
    rw [natAbs_turn_fst m.sign_ok, natAbs_turn_snd m.sign_ok]
  have himage (x : neighbourhood F r) : (P.fine ⟨x.val, hx x⟩).val ∈ neighbourhood F' r := by
    obtain ⟨y, hy, hd⟩ := mem_nbhd.mp x.2
    obtain ⟨v, hv, _, _, he⟩ := exists_offs x.val y
    rw [hoff y hy ⟨x.val, hx x⟩ v (hv.le.trans hd) he]
    refine mem_nbhd.mpr ⟨_, (hF' _).mpr ⟨y, hy, rfl⟩, (siteDist_add_offs_le _ _).trans ?_⟩
    rw [hlen]
    exact hv.le.trans hd
  let f : neighbourhood F r → neighbourhood F' r :=
    fun x => ⟨(P.fine ⟨x.val, hx x⟩).val, himage x⟩
  have hfinj : Function.Injective f := by
    intro x z h
    have h' : (P.fine ⟨x.val, hx x⟩).val = (P.fine ⟨z.val, hx z⟩).val :=
      congrArg (fun a => a.val) h
    have h'' := P.fine.injective (Subtype.ext h')
    exact Subtype.ext (congrArg (fun a : Dom g A s => a.val) h'')
  have hfsurj : Function.Surjective f := by
    intro z
    obtain ⟨w, hw, hd⟩ := mem_nbhd.mp z.2
    obtain ⟨y, hy, rfl⟩ := (hF' w).mp hw
    obtain ⟨v, hv, _, _, he⟩ := exists_offs z.val (P.fine ⟨y, hdom y hy⟩).val
    have hv' : (turn m.sign v).1.natAbs + (turn m.sign v).2.natAbs ≤ r := by
      rw [hlen]
      exact hv.le.trans hd
    have hmemx : y + offs g.fine (turn m.sign v) ∈ neighbourhood F r :=
      mem_nbhd.mpr ⟨y, hy, (siteDist_add_offs_le _ _).trans hv'⟩
    refine ⟨⟨_, hmemx⟩, Subtype.ext ?_⟩
    have h := hoff y hy ⟨_, hx ⟨_, hmemx⟩⟩ (turn m.sign v) hv' rfl
    rw [turn_turn m.sign_ok, ← he] at h
    exact h
  refine ⟨Equiv.ofBijective f ⟨hfinj, hfsurj⟩, fun x => rfl, fun x => ?_⟩
  change x.val ∈ F ↔ (P.fine ⟨x.val, hx x⟩).val ∈ F'
  constructor
  · exact fun h => (hF' _).mpr ⟨x.val, h, rfl⟩
  · intro h
    obtain ⟨y, hy, he⟩ := (hF' _).mp h
    have h' := P.fine.injective (Subtype.ext he)
    have h'' : y = x.val := congrArg (fun a : Dom g A s => a.val) h'
    exact h'' ▸ hy

end Lift

end GluedFineMatch

open GluedFineMatch in
/-- The fine sites about a connected set of blocks in the inner quarter of a match have a match
of margin `L s / 4`, given by the lift (P2:L973–978, L2764–2770). -/
theorem GluedFineMatch.proof : GluedFineMatch.Stmt := by
  intro g g' hg hg' hL A A' s m hs hsame hcross P hP B₀ hB hconn F hF hFB
  have hL2 : 2 ≤ g.L := hg.2.1
  have hS : g.L * s / 4 ≤ g.L * (s / 4 + 1) := by
    have h : g.L * s ≤ g.L * (4 * (s / 4) + 3) := Nat.mul_le_mul_left _ (by omega)
    have e : g.L * (4 * (s / 4) + 3) = 4 * (g.L * (s / 4 + 1)) - g.L := by
      rw [show 4 * (g.L * (s / 4 + 1)) = g.L * (4 * (s / 4) + 3) + g.L by ring,
        Nat.add_sub_cancel]
    omega
  have hSK : g.L * s / 4 + 1 ≤ g.L * (s - s / 4 + 1) := by
    have h := Nat.mul_le_mul_left g.L (show s / 4 + 2 ≤ s - s / 4 + 1 by omega)
    have e : g.L * (s / 4 + 2) = g.L * (s / 4 + 1) + g.L := by ring
    omega
  have hnear (y : g.X) (hy : y ∈ F) : g.index y ∈ neighbourhood A (s / 4) := hB (hFB y hy)
  have hdom (y : g.X) (hy : y ∈ F) : g.index y ∈ neighbourhood A s :=
    nbhd_mono (Nat.div_le_self _ _) (hnear y hy)
  have h34 (x : neighbourhood F (g.L * s / 4)) : g.index x.val ∈ neighbourhood A (3 * s / 4) := by
    obtain ⟨y, hy, hd⟩ := mem_nbhd.mp x.2
    exact near_index hg (hnear y hy) (hd.trans hS) (by omega)
  have hx (x : neighbourhood F (g.L * s / 4)) : g.index x.val ∈ neighbourhood A s :=
    nbhd_mono (by omega) (h34 x)
  obtain ⟨x0, hx0⟩ := hF
  let y0 : Dom g A s := ⟨x0, hdom x0 hx0⟩
  -- the images of the sites of `F`
  let F' : Finset g'.X := F.attach.image fun y => (P.fine ⟨y.val, hdom y.val y.2⟩).val
  have hF' (w : g'.X) : w ∈ F' ↔ ∃ y, ∃ hy : y ∈ F, (P.fine ⟨y, hdom y hy⟩).val = w := by
    simp [F']
  have hk : s / 4 + (s / 4 + 1) + 3 ≤ s := by omega
  -- offsets about a site of `F`
  have hoff (y : g.X) (hy : y ∈ F) (x : Dom g A s) (v : ℤ × ℤ)
      (hv : v.1.natAbs + v.2.natAbs ≤ g.L * s / 4) (he : x.val = y + offs g.fine v) :
      (P.fine x).val = (P.fine ⟨y, hdom y hy⟩).val + offs g'.fine (turn m.sign v) :=
    lift_path P hg hg' hP hk (y := ⟨y, hdom y hy⟩) (hnear y hy) v (hv.trans hS) he
  obtain ⟨e, he, hchanged⟩ := nbhd_equiv P F F' (g.L * s / 4) hdom hF' hx hoff
  -- the displacement is one constant
  have hconst (y : g.X) (hy : y ∈ F) (j : Fin 2) :
      Agree m.sameGrid g'.fine (disp P j ⟨y, hdom y hy⟩) (disp P j y0) :=
    shift_const P hg hg' hL hP hsame hs hB hconn y0 _ (hFB x0 hx0) (hFB y hy) j
  have hall (x : neighbourhood F (g.L * s / 4)) (j : Fin 2) :
      Agree m.sameGrid g'.fine (disp P j ⟨x.val, hx x⟩) (disp P j y0) := by
    obtain ⟨y, hy, hd⟩ := mem_nbhd.mp x.2
    obtain ⟨v, hv, _, _, he⟩ := exists_offs x.val y
    have hv' : v.1.natAbs + v.2.natAbs ≤ g.L * s / 4 := hv.le.trans hd
    exact (shift_path P hg hg' hL hP hsame hk (y := ⟨y, hdom y hy⟩) (z := ⟨x.val, hx x⟩)
      (hnear y hy) v (hv'.trans hS) (by omega) he j).trans (hconst y hy j)
  -- the coordinates of the images, in the target torus
  have hcoord (x : neighbourhood F (g.L * s / 4)) (j : Fin 2) :
      cx (P.fine ⟨x.val, hx x⟩).val j =
        ((m.sign j * ((cx x.val j).val : ℤ) + disp P j y0 : ℤ) : ZMod g'.fine) := by
    rw [Int.cast_add, ← (hall x j).1]
    unfold disp
    push_cast
    rw [ZMod.natCast_zmod_val]
    ring
  -- between grids the sites stay away from the cut
  have hinner (x : neighbourhood F (g.L * s / 4)) (j : Fin 2) (h : m.sameGrid = false) :
      1 ≤ (cx x.val j).val ∧ (cx x.val j).val + 2 ≤ g.fine := by
    obtain ⟨y, hy, hd⟩ := mem_nbhd.mp x.2
    obtain ⟨v, hv, _, _, he⟩ := exists_offs x.val y
    have hfar := moved_far (m := m) hg (y := ⟨y, hdom y hy⟩) (hnear y hy) (j := j) (Or.inl h)
    have hvj := natAbs_axis_le v j
    have hval := val_add_far hfar (v := ![v.1, v.2] j) (by omega)
    rw [← cx_add_offs, ← he] at hval
    obtain ⟨h1, h2⟩ := hfar
    change g.L * (s - s / 4 + 1) ≤ (cx y j).val at h1
    change (cx y j).val + g.L * (s - s / 4 + 1) + 1 ≤ g.fine at h2
    change ((cx x.val j).val : ℤ) = (cx y j).val + ![v.1, v.2] j at hval
    omega
  have hadj (x z : neighbourhood F (g.L * s / 4)) :
      siteDist (e x).val (e z).val = 1 ↔ siteDist x.val z.val = 1 := by
    refine adj_iff m.sign_ok (c := fun j => disp P j y0) (fun j => by rw [he]; exact hcoord x j)
      (fun j => by rw [he]; exact hcoord z j) ?_
    cases h : m.sameGrid with
    | true => exact Or.inl (hsame h).1
    | false => exact Or.inr ⟨(hcross h).1, fun j => ⟨hinner x j h, hinner z j h⟩⟩
  -- an axis on which the fine sites move is one on which the blocks move
  have hmoved (j : Fin 2) (h : m.sameGrid = false ∨ m.sign j ≠ 1 ∨ disp P j y0 ≠ 0) :
      Moved m j := by
    by_contra hc
    have h0 := unmoved P hg hg' hL hP hsame y0 hc
    rcases h with h | h | h
    · exact hc (Or.inl h)
    · exact h h0.2
    · apply h
      unfold disp
      rw [h0.1, h0.2, one_mul, sub_self]
  refine ⟨F', {
    equiv := e
    changed := hchanged
    adjacency := hadj
    sign := m.sign
    shift := fun j => disp P j y0
    sign_ok := m.sign_ok
    sameGrid := m.sameGrid
    same_side := fun h => (hsame h).1
    cross := fun h => ⟨(hcross h).1, (m.cross h).2⟩
    coordinate := fun x j => ?_
    margin := fun a ha j h => ?_
    target_margin := fun a ha j hsm h => ?_ }, rfl,
    fun x => ⟨h34 x, hx x, he x⟩⟩
  · have key : if m.sameGrid then
        ((cx (P.fine ⟨x.val, hx x⟩).val j).val : ℤ) =
          m.sign j * ((cx x.val j).val : ℤ) + disp P j y0
      else (((cx (P.fine ⟨x.val, hx x⟩).val j).val : ℤ) : ZMod g'.fine) =
          ((m.sign j * ((cx x.val j).val : ℤ) + disp P j y0 : ℤ) : ZMod g'.fine) := by
      split
      · rename_i h
        have h' := (hall x j).2 h
        rw [← h']
        unfold disp
        ring
      · rw [Int.cast_natCast, ZMod.natCast_zmod_val]
        exact hcoord x j
    rw [← he x] at key
    fin_cases j <;> exact key
  · have hm := moved_far (m := m) hg (y := ⟨a, hdom a ha⟩) (hnear a ha) (hmoved j h)
    obtain ⟨h1, h2⟩ := hm
    change g.L * (s - s / 4 + 1) ≤ (cx a j).val at h1
    change (cx a j).val + g.L * (s - s / 4 + 1) + 1 ≤ g.fine at h2
    have key : g.L * s / 4 + 1 ≤ (cx a j).val ∧ (cx a j).val + g.L * s / 4 + 2 ≤ g.fine := by
      omega
    fin_cases j <;> exact key
  · obtain ⟨⟨y, hy⟩, _, rfl⟩ := Finset.mem_image.mp ha
    have hmv := hmoved j (Or.inr h)
    have hblk : m.sign j ≠ 1 ∨ m.shift j ≠ 0 := by
      rcases hmv with h' | h'
      · rw [hsm] at h'
        exact absurd h' (by decide)
      · exact h'
    have hm := target_far P hg' (y := ⟨y, hdom y hy⟩) (hnear y hy) hsm hblk
    rw [← hL] at hm
    obtain ⟨h1, h2⟩ := hm
    change g.L * (s - s / 4 + 1) ≤ (cx (P.fine ⟨y, hdom y hy⟩).val j).val at h1
    change (cx (P.fine ⟨y, hdom y hy⟩).val j).val + g.L * (s - s / 4 + 1) + 1 ≤ g'.fine at h2
    have key : g.L * s / 4 + 1 ≤ (cx (P.fine ⟨y, hdom y hy⟩).val j).val ∧
        (cx (P.fine ⟨y, hdom y hy⟩).val j).val + g.L * s / 4 + 2 ≤ g'.fine := by
      omega
    fin_cases j <;> exact key

end SigmaModel
