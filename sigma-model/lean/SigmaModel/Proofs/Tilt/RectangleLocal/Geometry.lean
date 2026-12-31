module

public import SigmaModel.Defs.Tilt.Rectangles
public import SigmaModel.Proofs.Cal.TestsLocal.Ancestor
public import SigmaModel.Proofs.Cal.SamplingLaw.Seeds

/-!
# Geometry of the vertex rectangles, for `TiltRectangleLocalization`
P2:L5305–5309: for a site `x` of the twice trimmed square, every spin within one collar of the
descendants of the offsets of `x` is produced by vertices of the vertex rectangle alone.
-/

public section

namespace SigmaModel.TiltRectangleLocalization

open Compact Stiff Cal Tilt

/-- A spin in the faces incident to the vertex `z` is within one mesh of the corner of `z`. -/
theorem incident_near {R K : ℕ} [NeZero (R / K)] (hKR : K ∣ R) (z : Site (R / K) (R / K))
    (p : Site R R) (hp : p ∈ incident (R := R) (K := K) z) :
    ∃ t₁ t₂ : ℤ, |t₁| ≤ K ∧ |t₂| ≤ K ∧
      p.1 = ((K * z.1.val : ℕ) : ZMod R) + (t₁ : ZMod R) ∧
      p.2 = ((K * z.2.val : ℕ) : ZMod R) + (t₂ : ZMod R) := by
  have hmod : R % K = 0 := Nat.mod_eq_zero_of_dvd hKR
  have hRK : K * (R / K) = R := Nat.mul_div_cancel' hKR
  have hstart : ∀ c : ℕ, terminalStart K R c = K * c := fun c => by
    simp [terminalStart, hmod]
  have hwidth : ∀ c : ℕ, axisWidth K R c = K := fun c => by
    simp [axisWidth, hmod]
  -- moving a vertex back by zero or one moves its corner back by zero or one mesh
  have hshift : ∀ (a e : ZMod (R / K)) (δ : ℕ), e = (δ : ZMod (R / K)) →
      ((K * (a - e).val : ℕ) : ZMod R) = ((K * a.val : ℕ) : ZMod R) - ((K * δ : ℕ) : ZMod R) := by
    intro a e δ he
    have h : (((K * (a - e).val : ℕ) : ℤ) : ZMod R) =
        ((((K * a.val : ℕ) : ℤ) - ((K * δ : ℕ) : ℤ) : ℤ) : ZMod R) := by
      rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
      have h0 : (((a.val : ℤ) - δ - (a - e).val : ℤ) : ZMod (R / K)) = 0 := by
        push_cast
        rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, he]
        ring
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
      obtain ⟨c, hc⟩ := h0
      refine ⟨c, ?_⟩
      have hRK' : (R : ℤ) = (K : ℤ) * ((R / K : ℕ) : ℤ) := by exact_mod_cast hRK.symm
      push_cast at hc hRK' ⊢
      linear_combination (K : ℤ) * hc - c * hRK'
    simpa only [Int.cast_sub, Int.cast_natCast] using h
  have key : ∀ (e : Site (R / K) (R / K)) (δ₁ δ₂ : ℕ), δ₁ ≤ 1 → δ₂ ≤ 1 →
      e.1 = (δ₁ : ZMod (R / K)) → e.2 = (δ₂ : ZMod (R / K)) →
      p ∈ faceSites (R := R) (K := K) (z - e) →
      ∃ t₁ t₂ : ℤ, |t₁| ≤ K ∧ |t₂| ≤ K ∧
        p.1 = ((K * z.1.val : ℕ) : ZMod R) + (t₁ : ZMod R) ∧
        p.2 = ((K * z.2.val : ℕ) : ZMod R) + (t₂ : ZMod R) := by
    intro e δ₁ δ₂ hδ₁ hδ₂ he₁ he₂ hmem
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hmem
    have hb : ∀ (v δ : ℕ), v ≤ K → δ ≤ 1 → |(v : ℤ) - (K * δ : ℕ)| ≤ K := by
      intro v δ hv hδ
      have hKδ : K * δ ≤ K := (Nat.mul_le_mul_left K hδ).trans_eq (mul_one K)
      rw [abs_le]
      omega
    have h1 : w.1.val ≤ K := (Nat.le_of_lt_succ w.1.isLt).trans_eq (hwidth _)
    have h2 : w.2.val ≤ K := (Nat.le_of_lt_succ w.2.isLt).trans_eq (hwidth _)
    refine ⟨w.1.val - (K * δ₁ : ℕ), w.2.val - (K * δ₂ : ℕ), hb _ _ h1 hδ₁, hb _ _ h2 hδ₂,
      ?_, ?_⟩
    · change ((terminalStart K R (z.1 - e.1).val : ℕ) : ZMod R) + (w.1.val : ZMod R) = _
      rw [hstart, hshift _ _ δ₁ he₁, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
      ring
    · change ((terminalStart K R (z.2 - e.2).val : ℕ) : ZMod R) + (w.2.val : ZMod R) = _
      rw [hstart, hshift _ _ δ₂ he₂, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
      ring
  simp only [incident, Finset.mem_union] at hp
  rcases hp with ((h | h) | h) | h
  · exact key 0 0 0 zero_le_one zero_le_one (by simp) (by simp) (by rwa [sub_zero])
  · exact key (step (R / K) (R / K) 0) 1 0 le_rfl zero_le_one (by simp [step]) (by simp [step]) h
  · exact key (step (R / K) (R / K) 1) 0 1 zero_le_one le_rfl (by simp [step]) (by simp [step]) h
  · exact key (step (R / K) (R / K) 0 + step (R / K) (R / K) 1) 1 1 le_rfl le_rfl
      (by simp [step]) (by simp [step]) (by rwa [← sub_sub])

/-- The quotient of an offset of at most a few coarse cells by the cell side is at most the
collar. -/
theorem quotient_bound {N N' r d A₀ K : ℕ} {α δ t e : ℤ} (hN : 2 ≤ N) (hN' : N' ≤ N)
    (hr : r ≤ N) (hα : |α| ≤ A₀) (hδ : |δ| ≤ d) (ht : |t| ≤ K) (hd : 2 * (A₀ + K + 1) ≤ d)
    (he : e = (N' : ℤ) * α + r - δ - t) : |e / (N : ℤ)| ≤ d := by
  have hN0 : (0 : ℤ) < N := by exact_mod_cast (by omega : 0 < N)
  have h1 : |(N' : ℤ) * α| ≤ (N : ℤ) * A₀ := by
    rw [abs_mul, Nat.abs_cast]
    exact mul_le_mul (by exact_mod_cast hN') hα (abs_nonneg _) hN0.le
  have h2 : (r : ℤ) ≤ N := by exact_mod_cast hr
  have h3 : (d : ℤ) * 2 ≤ d * N :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hN) (by positivity)
  have h4 : (N : ℤ) * (2 * (A₀ + K + 1)) ≤ N * d :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hd) hN0.le
  have h5 : (K : ℤ) * 1 ≤ K * N :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega : 1 ≤ N)) (by positivity)
  have h6 : |e| ≤ |(N' : ℤ) * α| + r + |δ| + |t| := by
    rw [he]
    refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ?_ le_rfl)) le_rfl)
    exact (abs_add_le _ _).trans_eq (by rw [Nat.abs_cast])
  have hle : |e| ≤ (d : ℤ) * N := by
    have h7 : (N : ℤ) * (2 * (A₀ + K + 1)) = 2 * (N * A₀) + 2 * (K * N) + 2 * N := by ring
    have h8 : (N : ℤ) * d = d * N := mul_comm _ _
    omega
  obtain ⟨hlo, hhi⟩ := abs_le.mp hle
  rw [abs_le]
  exact ⟨(Int.le_ediv_iff_mul_le hN0).mpr (by rwa [neg_mul]), Int.ediv_le_of_le_mul hN0 hhi⟩

/-- One coordinate of the projection of a nearby vertex corner to the terminal square. -/
theorem coordinate_near {m L K k j R R' d A₀ z : ℕ} [NeZero m] [NeZero R] [NeZero R']
    (hL : 2 ≤ L) (hjk : j < k) (hR : R = m * L ^ k) (hR' : R' = m * L ^ j)
    (hd : 2 * (A₀ + K + 1) ≤ d) (x : ZMod m) {α δ t : ℤ} (hα : |α| ≤ A₀) (hδ : |δ| ≤ d)
    (ht : |t| ≤ K) (y : ZMod R')
    (hy : y = ((L ^ j * x.val : ℕ) : ZMod R') + (α : ZMod R')) (w p : ZMod R)
    (hw : w.val / L ^ (k - j) = y.val) (hp : p = w - (δ : ZMod R))
    (hz : p = ((K * z : ℕ) : ZMod R) + (t : ZMod R)) :
    ∃ f : ℤ, |f| ≤ d ∧ ((K * z / L ^ k : ℕ) : ZMod m) = x + (f : ZMod m) := by
  set N := L ^ k with hN
  set N' := L ^ (k - j) with hN'
  have hsplit : N' * L ^ j = N := by
    rw [hN, hN', ← pow_add, Nat.sub_add_cancel hjk.le]
  have hN'N : N' ≤ N := Nat.pow_le_pow_right (by omega) (Nat.sub_le k j)
  have hN2 : 2 ≤ N := hL.trans (Nat.le_self_pow (by omega) L)
  have hN'0 : 0 < N' := pow_pos (by omega) _
  have hy' : (((y.val : ℤ) - ((L : ℤ) ^ j * x.val + α) : ℤ) : ZMod R') = 0 := by
    push_cast
    rw [ZMod.natCast_zmod_val, hy]
    push_cast
    ring
  have hw' : (((w.val : ℤ) - δ - ((K : ℤ) * z + t) : ℤ) : ZMod R) = 0 := by
    have h := hp.symm.trans hz
    push_cast at h ⊢
    rw [ZMod.natCast_zmod_val]
    linear_combination h
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hy' hw'
  obtain ⟨e₁, he₁⟩ := hy'
  obtain ⟨e₂, he₂⟩ := hw'
  set r := w.val % N' with hr
  have hrN : r < N' := Nat.mod_lt _ hN'0
  have hwr : (w.val : ℤ) = (N' : ℤ) * y.val + r := by
    have h := Nat.div_add_mod w.val N'
    rw [hw] at h
    exact_mod_cast h.symm
  set e : ℤ := (N' : ℤ) * α + r - δ - t with he
  have hsplitZ : (N' : ℤ) * (L : ℤ) ^ j = N := by exact_mod_cast hsplit
  have hRZ : (R : ℤ) = (m : ℤ) * N := by exact_mod_cast hR
  have hR'Z : (R' : ℤ) = (m : ℤ) * (L : ℤ) ^ j := by exact_mod_cast hR'
  have hKz : (K : ℤ) * z = e + ((x.val : ℤ) + (m : ℤ) * (e₁ - e₂)) * N := by
    rw [hR'Z] at he₁
    rw [hRZ] at he₂
    rw [he]
    linear_combination -he₂ + hwr + (N' : ℤ) * he₁ + ((x.val : ℤ) + m * e₁) * hsplitZ
  refine ⟨e / N, quotient_bound hN2 hN'N (hrN.le.trans hN'N) hα hδ ht hd he, ?_⟩
  · have hdiv : ((K * z / N : ℕ) : ℤ) = e / N + ((x.val : ℤ) + (m : ℤ) * (e₁ - e₂)) := by
      rw [Int.natCast_ediv, Nat.cast_mul, hKz,
        Int.add_mul_ediv_right _ _ (by exact_mod_cast (by omega : N ≠ 0))]
    have h := congrArg (fun a : ℤ => (a : ZMod m)) hdiv
    simp only [Int.cast_natCast, Int.cast_add, Int.cast_mul, ZMod.natCast_self, zero_mul,
      add_zero, ZMod.natCast_zmod_val] at h
    rw [h, add_comm]

/-- A shift by at most one collar keeps a site of the twice trimmed square in the once trimmed
square. -/
theorem trimmed_shift {m h b : ℕ} (o x q : Site m m) (i : Tile h b) (hx : x ∈ trimmed o i 2)
    {f₁ f₂ : ℤ} (h₁ : |f₁| ≤ collar b) (h₂ : |f₂| ≤ collar b)
    (hq₁ : q.1 = x.1 + (f₁ : ZMod m)) (hq₂ : q.2 = x.2 + (f₂ : ZMod m)) :
    q ∈ trimmed o i 1 := by
  obtain ⟨u, hu, hux⟩ := Finset.mem_image.mp hx
  rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hu
  rw [abs_le] at h₁ h₂
  have key : ∀ (c v : ℕ) (f : ℤ) (a : ZMod m), v < b - 2 * 2 * collar b →
      -(collar b : ℤ) ≤ f → f ≤ collar b →
      a + ((c + 2 * collar b : ℕ) : ZMod m) + (v : ZMod m) + (f : ZMod m) =
        a + ((c + 1 * collar b : ℕ) : ZMod m) +
          ((((collar b : ℤ) + v + f).toNat : ℕ) : ZMod m) ∧
      ((collar b : ℤ) + v + f).toNat < b - 2 * 1 * collar b := by
    intro c v f a hv hf hf'
    have h0 : 0 ≤ (collar b : ℤ) + v + f := by omega
    refine ⟨?_, by omega⟩
    have hcast : ((((collar b : ℤ) + v + f).toNat : ℕ) : ZMod m) =
        (((collar b : ℤ) + v + f : ℤ) : ZMod m) := by
      rw [← Int.cast_natCast (R := ZMod m), Int.toNat_of_nonneg h0]
    rw [hcast]
    push_cast
    ring
  have k₁ := key (b * i.1.val) u.1 f₁ o.1 hu.1 h₁.1 h₁.2
  have k₂ := key (b * i.2.val) u.2 f₂ o.2 hu.2 h₂.1 h₂.2
  refine Finset.mem_image.mpr ⟨(((collar b : ℤ) + u.1 + f₁).toNat,
    ((collar b : ℤ) + u.2 + f₂).toNat), ?_, ?_⟩
  · rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
    exact ⟨k₁.2, k₂.2⟩
  · have hx₁ := congrArg Prod.fst hux
    have hx₂ := congrArg Prod.snd hux
    simp only [Prod.fst_add, Prod.snd_add] at hx₁ hx₂
    refine Prod.ext ?_ ?_
    · rw [hq₁, ← hx₁]
      exact k₁.1.symm
    · rw [hq₂, ← hx₂]
      exact k₂.1.symm

/-- The vertices whose faces contain a spin within one collar of the descendants of an offset
of `x` belong to the vertex rectangle, P2:L5305–5309. -/
theorem mem_vertexRectangle {s : Schedule} (hs : s.Valid) {j k : ℕ} (hjk : j < k)
    (hk : k ≤ s.J) (hmesh : s.mesh ∣ s.sideAt true s.J) {ik ij : Fin (s.J + 1)}
    (hikv : ik.val = s.J - k) (hijv : ij.val = s.J - j)
    [NeZero (s.sideAt true ik / s.mesh)] [NeZero (s.sideAt true ik)]
    (o x : s.LevelSite true (Fin.last s.J)) {h b : ℕ} (i : Tile h b)
    (hx : x ∈ trimmed o i 2) (α : Site 0 0) {A₀ : ℕ}
    (hα₁ : α.1.valMinAbs.natAbs ≤ A₀) (hα₂ : α.2.valMinAbs.natAbs ≤ A₀)
    (hd : 2 * (A₀ + s.mesh + 1) ≤ collar b)
    (p : Site (s.sideAt true ik) (s.sideAt true ik))
    (hp : p ∈ Compact.neighbourhood
      (descendants s hs true ik ij {placed s.L j x α}) (collar b))
    (z : Site (s.sideAt true ik / s.mesh) (s.sideAt true ik / s.mesh))
    (hz : p ∈ incident (R := s.sideAt true ik) (K := s.mesh) z) :
    z ∈ vertexRectangle hs ik o i := by
  have _ : NeZero (s.sideAt true ij) := s.levelNeZero hs true ij
  have _ : NeZero (s.sideAt true (Fin.last s.J : Fin (s.J + 1))) :=
    s.levelNeZero hs true (Fin.last s.J)
  have hR : s.sideAt true ik = s.sideAt true (Fin.last s.J : Fin (s.J + 1)) * s.L ^ k := by
    have e := CalTestsLocal.referenceSide_mul s (i := s.J - k) (j := s.J) (by omega) le_rfl
    rw [show s.J - (s.J - k) = k by omega] at e
    rw [hikv, Fin.val_last]
    exact e
  have hR' : s.sideAt true ij = s.sideAt true (Fin.last s.J : Fin (s.J + 1)) * s.L ^ j := by
    have e := CalTestsLocal.referenceSide_mul s (i := s.J - j) (j := s.J) (by omega) le_rfl
    rw [show s.J - (s.J - j) = j by omega] at e
    rw [hijv, Fin.val_last]
    exact e
  have hKR : s.mesh ∣ s.sideAt true ik := by
    rw [hR]
    exact hmesh.mul_right _
  have hikij : ik ≤ ij := Fin.le_def.mpr (by omega)
  have hikJ : ik ≤ Fin.last s.J := Fin.le_last ik
  -- the nearby descendant of the offset
  obtain ⟨w, hw, hdist⟩ := (Finset.mem_filter.mp hp).2
  have hanc := Finset.mem_singleton.mp (Finset.mem_filter.mp hw).2
  rw [CalTestsLocal.ancestor_reference hikij] at hanc
  have hlag : ij.val - ik.val = k - j := by omega
  rw [hlag] at hanc
  have hwval : ∀ v : ZMod (s.sideAt true ik),
      (((v.val / s.L ^ (k - j) : ℕ)) : ZMod (s.sideAt true ij)).val = v.val / s.L ^ (k - j) := by
    intro v
    refine ZMod.val_natCast_of_lt ?_
    have hL0 : 0 < s.L := lt_of_lt_of_le two_pos hs.2.1
    have e : s.sideAt true ik = s.sideAt true ij * s.L ^ (k - j) := by
      rw [hR, hR', mul_assoc, ← pow_add, Nat.add_sub_cancel' hjk.le]
    rw [Nat.div_lt_iff_lt_mul (pow_pos hL0 _), ← e]
    exact ZMod.val_lt v
  have hw₁ : w.1.val / s.L ^ (k - j) = (placed (R' := s.sideAt true ij) s.L j x α).1.val := by
    rw [← hwval]
    exact congrArg (fun a : Site (s.sideAt true ij) (s.sideAt true ij) => a.1.val) hanc
  have hw₂ : w.2.val / s.L ^ (k - j) = (placed (R' := s.sideAt true ij) s.L j x α).2.val := by
    rw [← hwval]
    exact congrArg (fun a : Site (s.sideAt true ij) (s.sideAt true ij) => a.2.val) hanc
  have hδ : ∀ a c : ZMod (s.sideAt true ik), a = c - (((c - a).valMinAbs : ℤ) : ZMod _) := by
    intro a c
    rw [ZMod.coe_valMinAbs, sub_sub_cancel]
  have hδb : (w.1 - p.1).valMinAbs.natAbs ≤ collar b ∧
      (w.2 - p.2).valMinAbs.natAbs ≤ collar b := by
    rw [← neg_sub p.1, ← neg_sub p.2, ZMod.natAbs_valMinAbs_neg, ZMod.natAbs_valMinAbs_neg]
    unfold siteDist at hdist
    omega
  have habs : ∀ (a : ℤ) (c : ℕ), a.natAbs ≤ c → |a| ≤ (c : ℤ) := by
    intro a c h
    rw [Int.abs_eq_natAbs]
    exact_mod_cast h
  obtain ⟨t₁, t₂, ht₁, ht₂, hp₁, hp₂⟩ := incident_near hKR z p hz
  obtain ⟨f₁, hf₁, hq₁⟩ := coordinate_near (z := z.1.val) hs.2.1 hjk hR hR' hd x.1
    (habs _ _ hα₁) (habs _ _ hδb.1) ht₁ _ rfl w.1 p.1 hw₁ (hδ _ _) hp₁
  obtain ⟨f₂, hf₂, hq₂⟩ := coordinate_near (z := z.2.val) hs.2.1 hjk hR hR' hd x.2
    (habs _ _ hα₂) (habs _ _ hδb.2) ht₂ _ rfl w.2 p.2 hw₂ (hδ _ _) hp₂
  -- the projection of the corner of `z`
  have hcorner : ∀ c : ZMod (s.sideAt true ik / s.mesh),
      ((terminalStart s.mesh (s.sideAt true ik) c.val : ℕ) : ZMod (s.sideAt true ik)).val =
        s.mesh * c.val := by
    intro c
    have hstart : terminalStart s.mesh (s.sideAt true ik) c.val = s.mesh * c.val := by
      simp [terminalStart, Nat.mod_eq_zero_of_dvd hKR]
    rw [hstart]
    refine ZMod.val_natCast_of_lt ?_
    calc s.mesh * c.val < s.mesh * (s.sideAt true ik / s.mesh) :=
          Nat.mul_lt_mul_of_pos_left (ZMod.val_lt c) hs.2.2.2.1
      _ = _ := Nat.mul_div_cancel' hKR
  have hlast : (Fin.last s.J).val - ik.val = k := by
    rw [Fin.val_last]
    omega
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  rw [CalTestsLocal.ancestor_reference hikJ, hlast]
  have h₁ : (spinSite (s.sideAt true ik) s.mesh z).1.val = s.mesh * z.1.val := hcorner z.1
  have h₂ : (spinSite (s.sideAt true ik) s.mesh z).2.val = s.mesh * z.2.val := hcorner z.2
  rw [h₁, h₂]
  exact trimmed_shift o x _ i hx hf₁ hf₂ hq₁ hq₂

end SigmaModel.TiltRectangleLocalization
