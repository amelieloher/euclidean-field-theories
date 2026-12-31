module

public import SigmaModel.Defs.Tilt.Windows
public import SigmaModel.Defs.Cal.Sampling

/-!
# Vertex windows and spin windows
For TiltTerminalRestore, P2:L5761–5767. The vertex positions are the lower corners of cells of
side `K`, except that the cells of the first row and column are wider by the remainder. The
vertex kernels of a vertex window read a spin window of radius `K(u+8)`, and the spin positions of
the vertices deep inside a vertex square are centres of spin windows inside the spin square.
-/

public section

open SigmaModel.Compact SigmaModel.Cal SigmaModel.Tilt

namespace SigmaModel.TiltTerminalRestore

variable {side K : ℕ} [NeZero side] [NeZero (side / K)]

omit [NeZero side] in
/-- The spin position of the vertex `a` steps beyond `y` is at distance between `Ka` and `Ka+K`
from the spin position of `y`. -/
theorem exists_spin_offset (hK : 0 < K) (y : ZMod (side / K)) (a : ℕ) (ha : a < side / K) :
    ∃ e : ℕ, K * a ≤ e ∧ e ≤ K * a + K ∧
      (terminalStart K side (y + (a : ZMod (side / K))).val : ZMod side) =
        (terminalStart K side y.val : ZMod side) + (e : ZMod side) := by
  have hm : side % K < K := Nat.mod_lt _ hK
  have hval : (y + (a : ZMod (side / K))).val = (y.val + a) % (side / K) := by
    rw [ZMod.val_add, ZMod.val_natCast_of_lt ha]
  have hy := y.val_lt
  by_cases hw : y.val + a < side / K
  · rw [Nat.mod_eq_of_lt hw] at hval
    have key : ∃ e : ℕ, K * a ≤ e ∧ e ≤ K * a + K ∧
        terminalStart K side (y.val + a) = terminalStart K side y.val + e := by
      unfold terminalStart
      rw [Nat.mul_add]
      by_cases h0 : y.val = 0
      · by_cases ha0 : a = 0
        · exact ⟨0, by simp [ha0], by omega, by simp [ha0]⟩
        · refine ⟨K * a + side % K, by omega, by omega, ?_⟩
          simp [h0, ha0]
      · refine ⟨K * a, le_rfl, by omega, ?_⟩
        rw [ite_eq_right (show y.val + a ≠ 0 by omega), ite_eq_right h0]
        omega
    obtain ⟨e, h1, h2, h3⟩ := key
    exact ⟨e, h1, h2, by rw [hval, h3, Nat.cast_add]⟩
  · have hz : (y.val + a) % (side / K) = y.val + a - side / K := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hz] at hval
    set z := y.val + a - side / K with hzdef
    set d := if z = 0 then 0 else side % K with hd
    have hdK : d ≤ side % K := by
      rw [hd]
      split <;> omega
    refine ⟨K * a + d, by omega, by omega, ?_⟩
    have hsum : terminalStart K side y.val + (K * a + d) =
        terminalStart K side z + side := by
      have h0 : y.val ≠ 0 := by omega
      have hza : y.val + a = z + side / K := by omega
      have hmul : K * y.val + K * a = K * z + K * (side / K) := by
        rw [← Nat.mul_add, ← Nat.mul_add, hza]
      have hs := Nat.div_add_mod side K
      unfold terminalStart
      rw [ite_eq_right h0, ← hd]
      omega
    rw [hval, ← Nat.cast_add, hsum, Nat.cast_add, ZMod.natCast_self, add_zero]

/-- Spin positions are no farther apart than `K` times the vertex distance, up to `K`, in each
coordinate. -/
theorem spin_coord_dist (hK : 0 < K) (x z : ZMod (side / K)) :
    ((terminalStart K side z.val : ZMod side) -
        (terminalStart K side x.val : ZMod side)).valMinAbs.natAbs ≤
      K * (z - x).valMinAbs.natAbs + K := by
  have hR : 0 < side / K := Nat.pos_of_ne_zero (NeZero.ne _)
  set d := (z - x).valMinAbs.natAbs with hd
  have hdR : d < side / K :=
    (ZMod.natAbs_valMinAbs_le _).trans_lt (Nat.div_lt_self hR one_lt_two)
  have hsmall : ∀ e : ℕ, (e : ZMod side).valMinAbs.natAbs ≤ e := by
    intro e
    rw [ZMod.valMinAbs_natAbs_eq_min, ZMod.val_natCast]
    exact (min_le_left _ _).trans (Nat.mod_le _ _)
  have hcases : z = x + (d : ZMod (side / K)) ∨ x = z + (d : ZMod (side / K)) := by
    have hc : ((z - x).valMinAbs : ZMod (side / K)) = z - x := ZMod.coe_valMinAbs _
    rcases Int.natAbs_eq (z - x).valMinAbs with h | h
    · left
      rw [h, ← hd, Int.cast_natCast] at hc
      rw [hc]
      ring
    · right
      rw [h, ← hd, Int.cast_neg, Int.cast_natCast] at hc
      linear_combination hc
  rcases hcases with h | h
  · obtain ⟨e, _, he, heq⟩ := exists_spin_offset (side := side) hK x d hdR
    rw [← h] at heq
    rw [heq, add_sub_cancel_left]
    exact (hsmall e).trans he
  · obtain ⟨e, _, he, heq⟩ := exists_spin_offset (side := side) hK z d hdR
    rw [← h] at heq
    rw [heq, sub_add_cancel_left, ZMod.natAbs_valMinAbs_neg]
    exact (hsmall e).trans he

theorem spinSite_dist (hK : 0 < K) (x z : Site (side / K) (side / K)) :
    siteDist (spinSite side K z) (spinSite side K x) ≤ K * siteDist z x + 2 * K := by
  have h1 := spin_coord_dist (side := side) hK x.1 z.1
  have h2 := spin_coord_dist (side := side) hK x.2 z.2
  unfold siteDist spinSite
  dsimp only
  rw [Nat.mul_add]
  omega

theorem spinSite_injective {side K : ℕ} [NeZero (side / K)] (hK : 0 < K) :
    Function.Injective (spinSite side K) := by
  intro x y h
  have hlt (z : ZMod (side / K)) : terminalStart K side z.val < side := by
    have hz := z.val_lt
    have hs := Nat.div_add_mod side K
    have hmul : K * (z.val + 1) ≤ K * (side / K) := Nat.mul_le_mul_left _ (by omega)
    rw [Nat.mul_add] at hmul
    unfold terminalStart
    split
    · rename_i h0
      rw [h0] at hmul ⊢
      omega
    · omega
  have mono : StrictMono (terminalStart K side) := by
    intro a b hab
    have hmul : K * (a + 1) ≤ K * b := Nat.mul_le_mul_left _ (by omega)
    rw [Nat.mul_add] at hmul
    have hm := Nat.mod_lt side hK
    have hb : b ≠ 0 := by omega
    unfold terminalStart
    rw [ite_eq_right hb]
    split <;> omega
  have key (a b : ZMod (side / K)) (hab : (terminalStart K side a.val : ZMod side) =
      (terminalStart K side b.val : ZMod side)) : a = b := by
    apply ZMod.val_injective
    apply mono.injective
    have := congrArg ZMod.val hab
    rwa [ZMod.val_natCast_of_lt (hlt a), ZMod.val_natCast_of_lt (hlt b)] at this
  exact Prod.ext (key _ _ (congrArg Prod.fst h)) (key _ _ (congrArg Prod.snd h))

/-- A spin in the faces at a vertex next to `y` is within `K d(y,x) + 8K` of the position of
`x`. -/
theorem incident_dist (hK : 0 < K) (x y : Site (side / K) (side / K)) (v : Site side side)
    (hv : v ∈ incident (R := side) (K := K) y) :
    siteDist v (spinSite side K x) ≤ K * siteDist y x + 8 * K := by
  have hsmall : ∀ e : ℕ, (e : ZMod side).valMinAbs.natAbs ≤ e := by
    intro e
    rw [ZMod.valMinAbs_natAbs_eq_min, ZMod.val_natCast]
    exact (min_le_left _ _).trans (Nat.mod_le _ _)
  have face : ∀ w : Site (side / K) (side / K), v ∈ faceSites (R := side) (K := K) w →
      siteDist v (spinSite side K w) ≤ 4 * K := by
    intro w hw
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hw
    have hlen (i : Fin 2) : sideLen (R := side) (K := K) w i ≤ 2 * K := by
      have hm := Nat.mod_lt side hK
      unfold sideLen axisWidth
      split <;> split <;> omega
    have h1 := z.1.isLt
    have h2 := z.2.isLt
    have h3 := hlen 0
    have h4 := hlen 1
    have h5 := hsmall z.1.val
    have h6 := hsmall z.2.val
    unfold siteDist
    simp only [Prod.fst_add, Prod.snd_add, add_sub_cancel_left]
    omega
  have near : ∀ w : Site (side / K) (side / K), v ∈ faceSites (R := side) (K := K) w →
      siteDist w y ≤ 2 → siteDist v (spinSite side K x) ≤ K * siteDist y x + 8 * K := by
    intro w hw hwy
    have htri : ∀ (n : ℕ) [NeZero n] (a b c : Site n n),
        siteDist a c ≤ siteDist a b + siteDist b c := fun n _ a b c => by
      have h := (ZMod.natAbs_valMinAbs_add_le (a.1 - b.1) (b.1 - c.1)).trans
        (Int.natAbs_add_le _ _)
      have h' := (ZMod.natAbs_valMinAbs_add_le (a.2 - b.2) (b.2 - c.2)).trans
        (Int.natAbs_add_le _ _)
      rw [sub_add_sub_cancel] at h h'
      unfold siteDist
      omega
    have hwx : siteDist w x ≤ 2 + siteDist y x := (htri _ w y x).trans (by omega)
    have hmul := Nat.mul_le_mul_left K hwx
    rw [Nat.mul_add] at hmul
    have h := (htri side v (spinSite side K w) (spinSite side K x)).trans
      (add_le_add (face w hw) (spinSite_dist hK x w))
    omega
  have hstep : ∀ i : Fin 2, (step (side / K) (side / K) i).1.valMinAbs.natAbs +
      (step (side / K) (side / K) i).2.valMinAbs.natAbs ≤ 1 := by
    have h1 : (1 : ZMod (side / K)).valMinAbs.natAbs ≤ 1 := by
      have h := ZMod.natAbs_valMinAbs_add_le (1 : ZMod (side / K)) 0
      rw [add_zero, ZMod.valMinAbs_zero, add_zero] at h
      rcases Nat.lt_or_ge 1 (side / K) with h2 | h2
      · have : Fact (1 < side / K) := ⟨h2⟩
        rw [ZMod.valMinAbs_natAbs_eq_min, ZMod.val_one]
        exact min_le_left _ _
      · have hR : 0 < side / K := Nat.pos_of_ne_zero (NeZero.ne _)
        have := ZMod.natAbs_valMinAbs_le (1 : ZMod (side / K))
        omega
    intro i
    fin_cases i <;> simpa [step] using h1
  have h0 := hstep 0
  have h1 := hstep 1
  unfold incident at hv
  simp only [Finset.mem_union] at hv
  rcases hv with ((hv | hv) | hv) | hv
  · exact near _ hv (by simp [siteDist])
  · refine near _ hv ?_
    unfold siteDist
    simp only [Prod.fst_sub, Prod.snd_sub, sub_sub_cancel_left, ZMod.natAbs_valMinAbs_neg]
    omega
  · refine near _ hv ?_
    unfold siteDist
    simp only [Prod.fst_sub, Prod.snd_sub, sub_sub_cancel_left, ZMod.natAbs_valMinAbs_neg]
    omega
  · refine near _ hv ?_
    have ha := (ZMod.natAbs_valMinAbs_add_le (-(step (side / K) (side / K) 0).1)
      (-(step (side / K) (side / K) 1).1)).trans (Int.natAbs_add_le _ _)
    have hb := (ZMod.natAbs_valMinAbs_add_le (-(step (side / K) (side / K) 0).2)
      (-(step (side / K) (side / K) 1).2)).trans (Int.natAbs_add_le _ _)
    simp only [ZMod.natAbs_valMinAbs_neg] at ha hb
    have e1 : (y - step (side / K) (side / K) 0 - step (side / K) (side / K) 1).1 - y.1 =
        -(step (side / K) (side / K) 0).1 + -(step (side / K) (side / K) 1).1 := by
      simp only [Prod.fst_sub]
      ring
    have e2 : (y - step (side / K) (side / K) 0 - step (side / K) (side / K) 1).2 - y.2 =
        -(step (side / K) (side / K) 0).2 + -(step (side / K) (side / K) 1).2 := by
      simp only [Prod.snd_sub]
      ring
    unfold siteDist
    rw [e1, e2]
    omega

/-- The vertex kernels of a vertex window read the spins of one spin window. -/
theorem incident_subset_window (hK : 0 < K) (x y : Site (side / K) (side / K)) (u : ℕ)
    (hy : y ∈ Compact.neighbourhood {x} u) :
    incident (R := side) (K := K) y ⊆
      Compact.neighbourhood {spinSite side K x} (K * (u + 8)) := by
  intro v hv
  have hyx : siteDist y x ≤ u := by simpa [Compact.neighbourhood] using hy
  have h := incident_dist hK x y v hv
  have hmul := Nat.mul_le_mul_left K hyx
  have : siteDist v (spinSite side K x) ≤ K * (u + 8) := by
    rw [Nat.mul_add]
    omega
  simpa [Compact.neighbourhood] using this

/-- A vertex at depth `u+10` in a vertex square has its spin window inside the spin square. -/
theorem spinSite_mem_interior (hK : 0 < K) (o : Site (side / K) (side / K)) (u h a b : ℕ)
    (hh : 2 * h ≤ side / K) (ha : u + 10 ≤ a) (ha' : a + (u + 10) ≤ h)
    (hb : u + 10 ≤ b) (hb' : b + (u + 10) ≤ h) :
    spinSite side K (o + ((a : ZMod (side / K)), (b : ZMod (side / K)))) ∈
      interiorCentres (square (spinSite side K o) (K * h)) (K * (u + 8)) := by
  have hmem : ∀ v : Site side side, (∃ i < K * h, ∃ j < K * h,
      spinSite side K o + ((i : ZMod side), (j : ZMod side)) = v) →
      v ∈ square (spinSite side K o) (K * h) := by
    rintro v ⟨i, hi, j, hj, rfl⟩
    exact Finset.mem_image.mpr ⟨(i, j), Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr hi, Finset.mem_range.mpr hj⟩, rfl⟩
  -- one coordinate
  have coord : ∀ (z : ZMod (side / K)) (c : ℕ), u + 10 ≤ c → c + (u + 10) ≤ h →
      ∀ t : ZMod side, t.valMinAbs.natAbs ≤ K * (u + 8) →
      (∃ i < K * h, (terminalStart K side z.val : ZMod side) + (i : ZMod side) =
        (terminalStart K side (z + (c : ZMod (side / K))).val : ZMod side) + t) ∧
      ∃ i < K * h, (terminalStart K side z.val : ZMod side) + (i : ZMod side) =
        (terminalStart K side (z + (c : ZMod (side / K))).val : ZMod side) := by
    intro z c hc hc' t ht
    obtain ⟨e, he, he', heq⟩ := exists_spin_offset (side := side) hK z c (by omega)
    have h1 := Nat.mul_le_mul_left K hc
    have h2 := Nat.mul_le_mul_left K hc'
    simp only [Nat.mul_add] at h1 h2 ht
    have htc : ((t.valMinAbs : ℤ) : ZMod side) = t := ZMod.coe_valMinAbs _
    have hn : ∃ n : ℕ, (n : ℤ) = e + t.valMinAbs ∧ n < K * h := by
      refine ⟨((e : ℤ) + t.valMinAbs).toNat, Int.toNat_of_nonneg (by omega), by omega⟩
    obtain ⟨n, hn, hnh⟩ := hn
    refine ⟨⟨n, hnh, ?_⟩, ⟨e, by omega, heq.symm⟩⟩
    have hcast := congrArg (fun w : ℤ => (w : ZMod side)) hn
    simp only [Int.cast_add, Int.cast_natCast, htc] at hcast
    rw [hcast, heq]
    ring
  unfold interiorCentres
  have h0 : (0 : ZMod side).valMinAbs.natAbs ≤ K * (u + 8) := by simp
  obtain ⟨i, hi, hie⟩ := (coord o.1 a ha ha' 0 h0).2
  obtain ⟨j, hj, hje⟩ := (coord o.2 b hb hb' 0 h0).2
  refine Finset.mem_filter.mpr ⟨hmem _ ⟨i, hi, j, hj, Prod.ext hie hje⟩, fun v hv => hmem v ?_⟩
  set p := spinSite side K (o + ((a : ZMod (side / K)), (b : ZMod (side / K)))) with hp
  have hvp : siteDist v p ≤ K * (u + 8) := by simpa [Compact.neighbourhood] using hv
  unfold siteDist at hvp
  obtain ⟨i', hi', hie'⟩ := (coord o.1 a ha ha' (v.1 - p.1) (by omega)).1
  obtain ⟨j', hj', hje'⟩ := (coord o.2 b hb hb' (v.2 - p.2) (by omega)).1
  refine ⟨i', hi', j', hj', Prod.ext ?_ ?_⟩
  · exact hie'.trans (add_sub_cancel p.1 v.1)
  · exact hje'.trans (add_sub_cancel p.2 v.2)

/-- The vertices of a square which are not deep inside it are few. -/
theorem card_square_sdiff_deep {R : ℕ} [NeZero R] (o : Site R R) (h M : ℕ) :
    (square o h \ (Finset.Ico M (h - M) ×ˢ Finset.Ico M (h - M)).image
      (fun k => o + ((k.1 : ZMod R), (k.2 : ZMod R)))).card ≤ 4 * M * h := by
  set f : ℕ × ℕ → Site R R := fun k => o + ((k.1 : ZMod R), (k.2 : ZMod R)) with hf
  set A := Finset.range h ×ˢ Finset.range h with hA
  set B := Finset.Ico M (h - M) ×ˢ Finset.Ico M (h - M) with hB
  have hBA : B ⊆ A := by
    intro k hk
    simp only [hA, hB, Finset.mem_product, Finset.mem_Ico, Finset.mem_range] at hk ⊢
    omega
  have hsub : square o h \ B.image f ⊆ (A \ B).image f := by
    intro v hv
    rw [Finset.mem_sdiff] at hv
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hv.1
    exact Finset.mem_image.mpr ⟨k, Finset.mem_sdiff.mpr
      ⟨hk, fun hkB => hv.2 (Finset.mem_image_of_mem f hkB)⟩, rfl⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
  rw [Finset.card_sdiff_of_subset hBA, hA, hB, Finset.card_product, Finset.card_product,
    Finset.card_range, Nat.card_Ico]
  rcases Nat.lt_or_ge h (2 * M) with hsmall | hbig
  · have h1 : h * h ≤ 4 * M * h := Nat.mul_le_mul_right _ (by omega)
    omega
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hbig
    have h1 : h - M - M = k := by omega
    rw [h1]
    have h2 : h * h ≤ k * k + 4 * M * h := by
      rw [hk]
      have e : (2 * M + k) * (2 * M + k) + 4 * M * M =
          k * k + 4 * M * (2 * M + k) := by ring
      omega
    omega

end SigmaModel.TiltTerminalRestore
