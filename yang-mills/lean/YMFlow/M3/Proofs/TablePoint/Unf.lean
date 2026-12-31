module

public import YMFlow.M3.Table.Comp

/-!
# x.table.point, helper: the definitions of Comp, unfolded

One equation (by `rfl`) for each definition of `M3/Table/Comp` that the proof rewrites with.
-/

@[expose] public section

namespace YMFlow.M3.Proofs.TablePoint

open YMFlow.M3.Table

theorem ud_unitM_0 : unitM 0 = 2 := rfl

theorem ud_unitM_1 : unitM 1 = 3 := rfl

theorem ud_unitM_2 : unitM 2 = 5 := rfl

theorem ud_unitM_3 : unitM 3 = 7 := rfl

theorem ud_unitM_4 : unitM 4 = 11 := rfl

theorem ud_unitM_5 : unitM 5 = 13 := rfl

theorem ud_unitM_6 : unitM 6 = 17 := rfl

theorem ud_unitM_7 : unitM 7 = 19 := rfl

theorem ud_unitM_8 : unitM 8 = 23 := rfl

theorem ud_monoMul (m m' : Nat) :
    monoMul m m' = m * m' := rfl

theorem ud_pneg (p : Poly) :
    pneg p = psmul (-1) p := rfl

theorem ud_zeroM :
    zeroM = 1 := rfl

theorem ud_pvar (v : Nat) :
    pvar v = [(unitM v, 1)] := rfl

theorem ud_idx4 :
    idx4 = [0, 1, 2, 3] := rfl

theorem ud_dl (i j : Nat) :
    dl i j = if i == j then 1 else 0 := rfl

theorem ud_om (a b : Nat) :
    om a b = if a == 0 && b == 1 then 1 else if a == 1 && b == 0 then -1 else 0 := rfl

theorem ud_om2 (a b : Nat) :
    om2 a b = if a == b && a < 2 then -1 else 0 := rfl

theorem ud_checkDiff (d : Poly) :
    checkDiff d = (d.all (fun t => wPow t.1 ≤ 4) && clearW 4 d == []) := rfl

theorem ud_jY (i k : Option Nat) (a : Nat) : jY i k a =
    (⟨xP a, pconst (dOpt i a), pconst (dOpt k a), []⟩) := rfl

theorem ud_jW (i k : Option Nat) : jW i k =
    (let w := pvar 4
  let w2 := pmul w w
  ⟨w, psmul (-2) (pmul (xO i) w2), psmul (-2) (pmul (xO k) w2),
    padd (psmul 8 (pmul (pmul (xO i) (xO k)) (pmul w2 w))) (psmul (-2 * dd i k) w2)⟩) := rfl

theorem ud_jS (i k : Option Nat) : jS i k =
    (let w := pvar 4
  ⟨pvar 5, pmul (xO i) w, pmul (xO k) w,
    padd (psmul (-2) (pmul (pmul (xO i) (xO k)) (pmul w w))) (psmul (dd i k) w)⟩) := rfl

theorem ud_d1 (i : Nat) (f : ZV) : d1 i f =
    (⟨f.z0.u, padd f.z1.u (psmul (-1 / 2) (pmul (perpP i) f.z0.a)),
    padd f.z2.u (psmul (-1 / 2) (pmul (perpP i) f.z1.a))⟩) := rfl

theorem ud_d2 (k : Nat) (f : ZV) : d2 k f =
    (⟨pneg f.z0.v, padd (pneg f.z1.v) (psmul (-1 / 2) (pmul (perpP k) f.z0.a)),
    padd (pneg f.z2.v) (psmul (-1 / 2) (pmul (perpP k) f.z1.a))⟩) := rfl

theorem ud_d12 (i k : Nat) (f : ZV) : d12 i k f =
    (let g := d2 k f
  let gu0 := pneg f.z0.uv
  let gu1 := padd (pneg f.z1.uv) (psmul (-1 / 2) (padd (psmul (om k i) f.z0.a) (pmul (perpP k) f.z0.u)))
  let gu2 := padd (pneg f.z2.uv) (psmul (-1 / 2) (padd (psmul (om k i) f.z1.a) (pmul (perpP k) f.z1.u)))
  ⟨gu0, padd gu1 (psmul (-1 / 2) (pmul (perpP i) g.p0)), padd gu2 (psmul (-1 / 2) (pmul (perpP i) g.p1))⟩) := rfl

theorem ud_colour (a b c : ZP) : colour a b c =
    (padd (pneg (padd (pmul (pmul a.p2 b.p0) c.p0) (padd (pmul (pmul a.p0 b.p2) c.p0) (pmul (pmul a.p0 b.p0) c.p2))))
    (psmul (1 / 2) (padd (pmul (pmul a.p1 b.p1) c.p0) (padd (pmul (pmul a.p1 b.p0) c.p1) (pmul (pmul a.p0 b.p1) c.p1))))) := rfl

theorem ud_pp : pp =
    (padd (pmul (xP 0) (xP 0)) (pmul (xP 1) (xP 1))) := rfl

theorem ud_r2P : r2P =
    (padd (padd (pmul (xP 0) (xP 0)) (pmul (xP 1) (xP 1))) (padd (pmul (xP 2) (xP 2)) (pmul (xP 3) (xP 3)))) := rfl

theorem ud_nChi (sign : Rat) (i : Nat) : nChi sign i =
    (⟨[], pmul (padd (psmul 6 (pvar 6)) (psmul 2 (pmul r2P (pvar 7)))) (perpP i),
    psmul (sign / 2) (pmul (pmul (pvar 6) pp) (xP i))⟩) := rfl

theorem ud_ghostVaried : ghostVaried =
    (padd (padd (ghost (nChi 1) gVal nRow) (ghost nStar gChiVal nRow)) (ghost nStar gVal (nChi (-1)))) := rfl

theorem ud_polyS (c0 c1 c2 : Rat) : polyS c0 c1 c2 =
    (padd (pconst c0) (padd (psmul c1 (pvar 5)) (psmul c2 (pmul (pvar 5) (pvar 5))))) := rfl

theorem ud_chi1 : chi1 =
    (pmul r2P (pvar 6)) := rfl

theorem ud_chi2 : chi2 =
    (pmul (pmul r2P r2P) (pvar 7)) := rfl

theorem ud_rowE1 : rowE1 =
    (padd (padd (pmul chi1 (polyS (19 / 6) 10 0)) (pmul chi2 (polyS (3 / 8) 4 0)))
  (psmul (-2) (pmul chi1 (polyS (-11 / 48) (31 / 12) 1)))) := rfl

theorem ud_rowE3 : rowE3 =
    (padd (padd (pmul chi1 (polyS (14 / 3) 4 0)) (pmul chi2 (polyS (5 / 8) 0 0)))
  (psmul (-2) (pmul chi1 (polyS (-3 / 16) (29 / 12) (-1))))) := rfl

theorem ud_target : target =
    (pmul (pmul (pvar 4) (pvar 4)) (padd rowE3 (pmul (pmul pp (pvar 4)) (padd rowE1 (pneg rowE3))))) := rfl

theorem ud_sumIdx (ps : List Poly) (ks : List Nat) : sumIdx ps ks =
    (ks.foldl (fun acc k => padd acc (ps.getD k [])) []) := rfl

theorem ud_unchangedIdx : unchangedIdx =
    ([0, 4, 8, 12, 16, 20, 24]) := rfl

theorem ud_variedIdx : variedIdx =
    ([1, 2, 3, 5, 6, 7, 9, 10, 11, 13, 14, 15, 17, 18, 19, 21, 22, 23, 25]) := rfl

theorem ud_integrandOf (ps : List Poly) : integrandOf ps =
    (padd (sumIdx ps variedIdx) (psmul (-2) (pmul (pmul r2P (pvar 6)) (sumIdx ps unchangedIdx)))) := rfl

theorem ud_integrand : integrand =
    (integrandOf pieces) := rfl

theorem ud_pieces : pieces =
    ([vgraph s012 1 none, vgraph s012 1 (some 0), vgraph s012 1 (some 1), vgraph s012 1 (some 2),
   vgraph s021 (-1) none, vgraph s021 (-1) (some 0), vgraph s021 (-1) (some 1), vgraph s021 (-1) (some 2),
   vgraph s102 (-1) none, vgraph s102 (-1) (some 0), vgraph s102 (-1) (some 1), vgraph s102 (-1) (some 2),
   vgraph s120 1 none, vgraph s120 1 (some 0), vgraph s120 1 (some 1), vgraph s120 1 (some 2),
   vgraph s201 1 none, vgraph s201 1 (some 0), vgraph s201 1 (some 1), vgraph s201 1 (some 2),
   vgraph s210 (-1) none, vgraph s210 (-1) (some 0), vgraph s210 (-1) (some 1), vgraph s210 (-1) (some 2),
   ghostUnchanged, ghostVaried]) := rfl

theorem ud_jK_some (i k : Option Nat) : jK i k (some 6) =
    ⟨pvar 6, psmul 2 (pmul (xO i) (pvar 7)), psmul 2 (pmul (xO k) (pvar 7)),
      padd (psmul 4 (pmul (pmul (xO i) (xO k)) (pvar 8))) (psmul (2 * dd i k) (pvar 7))⟩ := rfl

theorem ud_jK_none (i k : Option Nat) : jK i k none =
    ⟨[], psmul 2 (pmul (xO i) (pvar 6)), psmul 2 (pmul (xO k) (pvar 6)),
      padd (psmul 4 (pmul (pmul (xO i) (xO k)) (pvar 7))) (psmul (2 * dd i k) (pvar 6))⟩ := rfl

theorem ud_dOpt_some (i a : Nat) : dOpt (some i) a = dl i a := rfl

theorem ud_dOpt_none (a : Nat) : dOpt none a = 0 := rfl

theorem ud_xO_some (i : Nat) : xO (some i) = xP i := rfl

theorem ud_xO_none : xO none = [] := rfl

theorem ud_dd_none (k : Option Nat) : dd none k = 0 := rfl

theorem ud_dd_some_none (i : Nat) : dd (some i) none = 0 := rfl

theorem ud_dd_some_some (i k : Nat) : dd (some i) (some k) = dl i k := rfl

theorem ud_perpP_0 : perpP 0 = xP 1 := rfl

theorem ud_perpP_1 : perpP 1 = pneg (xP 0) := rfl

theorem ud_perpP_2 : perpP 2 = [] := rfl

theorem ud_perpP_3 : perpP 3 = [] := rfl

theorem ud_insT_nil (m : Nat) (c : Rat) : insT m c [] = [(m, c)] := rfl

theorem ud_ppow_zero (p : Poly) : ppow p 0 = pconst 1 := rfl

theorem ud_ppow_succ (p : Poly) (n : Nat) : ppow p (n + 1) = pmul p (ppow p n) := rfl

theorem ud_wSplit_zero (m : Nat) : wSplit 0 m = (0, m) := rfl

theorem ud_wSplit_succ (f m : Nat) : wSplit (f + 1) m = if m % 11 == 0 then ((wSplit f (m / 11)).1 + 1, (wSplit f (m / 11)).2) else (0, m) := rfl

theorem ud_insT_cons (m m' : Nat) (c c' : Rat) (t : Poly) : insT m c ((m', c') :: t) =
    match monoCmp m m' with
    | .lt => (m, c) :: (m', c') :: t
    | .eq => if c + c' == 0 then t else (m, c + c') :: t
    | .gt => (m', c') :: insT m c t := rfl

end YMFlow.M3.Proofs.TablePoint
