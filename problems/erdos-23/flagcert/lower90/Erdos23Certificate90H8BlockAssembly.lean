import Erdos23Certificate90H8CoreBridge
import Erdos23Certificate90H8CompressedEmpty
import Erdos23Certificate90H8Wide7Checked
import Erdos23Certificate90H8CorePlain2PureProof
import Erdos23Certificate90H8CorePack38Checked
import Erdos23Certificate90H8CorePack41Checked
import Erdos23Certificate90H8CorePack46Checked
import Erdos23Certificate90H8CorePack47Checked
import Erdos23Certificate90H8CorePack48Checked
import Erdos23Certificate90H8CorePack49Checked
import Erdos23Certificate90H8CorePack50Checked
import Erdos23Certificate90H8CorePack51Checked
import Erdos23Certificate90H8CoreSym44Proof
import Erdos23Certificate90H8CoreSym48Proof
import Erdos23Certificate90H8CoreSym53Proof
import Erdos23Certificate90H8CoreSym54Proof
import Erdos23Certificate90H8CoreTree38Proof
import Erdos23Certificate90H8CoreTree41Proof
import Erdos23Certificate90H8CoreTree46Proof
import Erdos23Certificate90H8CoreTree47Proof
import Erdos23Certificate90H8CoreTree49Proof
import Erdos23Certificate90H8CoreTree50Proof
import Erdos23Certificate90H8CoreTree51Proof
import Mathlib.Tactic.Abel

namespace Erdos23Certificate90H8
set_option maxHeartbeats 0
set_option maxRecDepth 20000

open Erdos23Enumeration

def block0 (B : AdjMatrix 8) : ℤ :=
  rawGroup0 B + (rawGroup1 B + (rawGroup3 B + (rawGroup4 B + (rawGroup5 B + 0))))

theorem blockEq0 (B : AdjMatrix 8) (tag4 : RootTagSource B 4 Erdos23Certificate103R1H8Core.models4) (tag5 : RootTagSource B 5 Erdos23Certificate103R1H8Core.models5) :
    block0 B = Erdos23Certificate90H8Core.g0 B + (Erdos23Certificate90H8Core.tg1 B tag4.tags + (Erdos23Certificate90H8Core.tg3 B tag5.tags + (Erdos23Certificate90H8Core.tg4 B tag5.tags + (Erdos23Certificate90H8Core.tg5 B tag5.tags + 0)))) := by
  unfold block0
  rw [coreGroup0 B, tagGroup1 B tag4, tagGroup3 B tag5, tagGroup4 B tag5, tagGroup5 B tag5]

def block1 (B : AdjMatrix 8) : ℤ :=
  rawGroup2 B + 0

theorem blockEq1 (B : AdjMatrix 8) (tag5 : RootTagSource B 5 Erdos23Certificate103R1H8Core.models5) :
    block1 B = Erdos23Certificate90H8Core.tg2 B tag5.tags + 0 := by
  unfold block1
  rw [tagGroup2 B tag5]

def block2 (B : AdjMatrix 8) : ℤ :=
  rawGroup7 B + 0

theorem blockEq2 (B : AdjMatrix 8) (tag6 : RootTagSource B 6 Erdos23Certificate103R1H8Core.models6) :
    block2 B = Erdos23Certificate90H8Core.tg7 B tag6.tags + 0 := by
  unfold block2
  rw [tagGroup7 B tag6]

def block3 (B : AdjMatrix 8) : ℤ :=
  rawGroup8 B + (rawGroup9 B + (rawGroup10 B + (rawGroup11 B + (rawGroup12 B + (rawGroup13 B + 0)))))

theorem blockEq3 (B : AdjMatrix 8) (tag6 : RootTagSource B 6 Erdos23Certificate103R1H8Core.models6) :
    block3 B = Erdos23Certificate90H8Core.tg8 B tag6.tags + (Erdos23Certificate90H8Core.tg9 B tag6.tags + (Erdos23Certificate90H8Core.tg10 B tag6.tags + (Erdos23Certificate90H8Core.tg11 B tag6.tags + (Erdos23Certificate90H8Core.tg12 B tag6.tags + (Erdos23Certificate90H8Core.tg13 B tag6.tags + 0))))) := by
  unfold block3
  rw [tagGroup8 B tag6, tagGroup9 B tag6, tagGroup10 B tag6, tagGroup11 B tag6, tagGroup12 B tag6, tagGroup13 B tag6]

def block4 (B : AdjMatrix 8) : ℤ :=
  rawGroup14 B + (rawGroup15 B + (rawGroup16 B + (rawGroup17 B + (rawGroup18 B + (rawGroup19 B + 0)))))

theorem blockEq4 (B : AdjMatrix 8) (tag6 : RootTagSource B 6 Erdos23Certificate103R1H8Core.models6) :
    block4 B = Erdos23Certificate90H8Core.tg14 B tag6.tags + (Erdos23Certificate90H8Core.tg15 B tag6.tags + (Erdos23Certificate90H8Core.tg16 B tag6.tags + (Erdos23Certificate90H8Core.tg17 B tag6.tags + (Erdos23Certificate90H8Core.tg18 B tag6.tags + (Erdos23Certificate90H8Core.tg19 B tag6.tags + 0))))) := by
  unfold block4
  rw [tagGroup14 B tag6, tagGroup15 B tag6, tagGroup16 B tag6, tagGroup17 B tag6, tagGroup18 B tag6, tagGroup19 B tag6]

def block5 (B : AdjMatrix 8) : ℤ :=
  rawGroup20 B + (rawGroup21 B + (rawGroup22 B + (rawGroup23 B + (rawGroup24 B + (rawGroup25 B + 0)))))

theorem blockEq5 (B : AdjMatrix 8) (tag6 : RootTagSource B 6 Erdos23Certificate103R1H8Core.models6) :
    block5 B = Erdos23Certificate90H8Core.tg20 B tag6.tags + (Erdos23Certificate90H8Core.tg21 B tag6.tags + (Erdos23Certificate90H8Core.tg22 B tag6.tags + (Erdos23Certificate90H8Core.tg23 B tag6.tags + (Erdos23Certificate90H8Core.tg24 B tag6.tags + (Erdos23Certificate90H8Core.tg25 B tag6.tags + 0))))) := by
  unfold block5
  rw [tagGroup20 B tag6, tagGroup21 B tag6, tagGroup22 B tag6, tagGroup23 B tag6, tagGroup24 B tag6, tagGroup25 B tag6]

def block6 (B : AdjMatrix 8) : ℤ :=
  rawGroup26 B + (rawGroup27 B + (rawGroup28 B + (rawGroup29 B + (rawGroup30 B + (rawGroup31 B + 0)))))

theorem blockEq6 (B : AdjMatrix 8) (tag6 : RootTagSource B 6 Erdos23Certificate103R1H8Core.models6) :
    block6 B = Erdos23Certificate90H8Core.tg26 B tag6.tags + (Erdos23Certificate90H8Core.tg27 B tag6.tags + (Erdos23Certificate90H8Core.tg28 B tag6.tags + (Erdos23Certificate90H8Core.tg29 B tag6.tags + (Erdos23Certificate90H8Core.tg30 B tag6.tags + (Erdos23Certificate90H8Core.tg31 B tag6.tags + 0))))) := by
  unfold block6
  rw [tagGroup26 B tag6, tagGroup27 B tag6, tagGroup28 B tag6, tagGroup29 B tag6, tagGroup30 B tag6, tagGroup31 B tag6]

def block7 (B : AdjMatrix 8) : ℤ :=
  rawGroup32 B + (rawGroup33 B + (rawGroup34 B + (rawGroup35 B + (rawGroup36 B + (rawGroup37 B + 0)))))

theorem blockEq7 (B : AdjMatrix 8) (tag6 : RootTagSource B 6 Erdos23Certificate103R1H8Core.models6) :
    block7 B = Erdos23Certificate90H8Core.tg32 B tag6.tags + (Erdos23Certificate90H8Core.tg33 B tag6.tags + (Erdos23Certificate90H8Core.tg34 B tag6.tags + (Erdos23Certificate90H8Core.tg35 B tag6.tags + (Erdos23Certificate90H8Core.tg36 B tag6.tags + (Erdos23Certificate90H8Core.tg37 B tag6.tags + 0))))) := by
  unfold block7
  rw [tagGroup32 B tag6, tagGroup33 B tag6, tagGroup34 B tag6, tagGroup35 B tag6, tagGroup36 B tag6, tagGroup37 B tag6]

def block8 (B : AdjMatrix 8) : ℤ :=
  rawGroup39 B + (rawGroup40 B + (rawGroup42 B + (rawGroup43 B + (rawGroup52 B + 0))))

theorem blockEq8 (B : AdjMatrix 8) (tag6 : RootTagSource B 6 Erdos23Certificate103R1H8Core.models6) :
    block8 B = Erdos23Certificate90H8Core.tg39 B tag6.tags + (Erdos23Certificate90H8Core.tg40 B tag6.tags + (Erdos23Certificate90H8Core.tg42 B tag6.tags + (Erdos23Certificate90H8Core.tg43 B tag6.tags + (Erdos23Certificate90H8Core.tg52 B tag6.tags + 0)))) := by
  unfold block8
  rw [tagGroup39 B tag6, tagGroup40 B tag6, tagGroup42 B tag6, tagGroup43 B tag6, tagGroup52 B tag6]

def block9 (B : AdjMatrix 8) : ℤ :=
  rawGroup38 B + 0

theorem blockEq9 (B : AdjMatrix 8) (hs : Symmetric B) (tag4 : RootTagSource B 4 Erdos23Certificate103R1H8Core.models4) :
    block9 B = Erdos23Certificate90H8Core.fast38 B tag4.tags + 0 := by
  unfold block9
  rw [tagGroup38 B hs tag4]
  rw [Erdos23Certificate90H8Core.fastOK38]

def block10 (B : AdjMatrix 8) : ℤ :=
  rawGroup41 B + 0

theorem blockEq10 (B : AdjMatrix 8) (hs : Symmetric B) (tag4 : RootTagSource B 4 Erdos23Certificate103R1H8Core.models4) :
    block10 B = Erdos23Certificate90H8Core.fast41 B tag4.tags + 0 := by
  unfold block10
  rw [tagGroup41 B hs tag4]
  rw [Erdos23Certificate90H8Core.fastOK41]

def block11 (B : AdjMatrix 8) : ℤ :=
  rawGroup44 B + 0

theorem blockEq11 (B : AdjMatrix 8) (hs : Symmetric B) (tag2 : RootTagSource B 2 Erdos23Certificate90H8Core.models2) :
    block11 B = Erdos23Certificate90H8Core.tg44 B tag2.tags + 0 := by
  unfold block11
  rw [tagGroup44 B hs tag2]

def block12 (B : AdjMatrix 8) : ℤ :=
  rawGroup46 B + 0

theorem blockEq12 (B : AdjMatrix 8) (hs : Symmetric B) (tag4 : RootTagSource B 4 Erdos23Certificate103R1H8Core.models4) :
    block12 B = Erdos23Certificate90H8Core.fast46 B tag4.tags + 0 := by
  unfold block12
  rw [tagGroup46 B hs tag4]
  rw [Erdos23Certificate90H8Core.fastOK46]

def block13 (B : AdjMatrix 8) : ℤ :=
  rawGroup47 B + 0

theorem blockEq13 (B : AdjMatrix 8) (hs : Symmetric B) (tag4 : RootTagSource B 4 Erdos23Certificate103R1H8Core.models4) :
    block13 B = Erdos23Certificate90H8Core.fast47 B tag4.tags + 0 := by
  unfold block13
  rw [tagGroup47 B hs tag4]
  rw [Erdos23Certificate90H8Core.fastOK47]

def block14 (B : AdjMatrix 8) : ℤ :=
  rawGroup48 B + 0

theorem blockEq14 (B : AdjMatrix 8) (hs : Symmetric B) (tag3 : RootTagSource B 3 Erdos23Certificate90H8Core.models3) :
    block14 B = Erdos23Certificate90H8Core.fast48 B tag3.tags + 0 := by
  unfold block14
  rw [tagGroup48 B hs tag3]
  rw [Erdos23Certificate90H8Core.fastOK48]

def block15 (B : AdjMatrix 8) : ℤ :=
  rawGroup49 B + 0

theorem blockEq15 (B : AdjMatrix 8) (hs : Symmetric B) (tag4 : RootTagSource B 4 Erdos23Certificate103R1H8Core.models4) :
    block15 B = Erdos23Certificate90H8Core.fast49 B tag4.tags + 0 := by
  unfold block15
  rw [tagGroup49 B hs tag4]
  rw [Erdos23Certificate90H8Core.fastOK49]

def block16 (B : AdjMatrix 8) : ℤ :=
  rawGroup50 B + 0

theorem blockEq16 (B : AdjMatrix 8) (hs : Symmetric B) (tag4 : RootTagSource B 4 Erdos23Certificate103R1H8Core.models4) :
    block16 B = Erdos23Certificate90H8Core.fast50 B tag4.tags + 0 := by
  unfold block16
  rw [tagGroup50 B hs tag4]
  rw [Erdos23Certificate90H8Core.fastOK50]

def block17 (B : AdjMatrix 8) : ℤ :=
  rawGroup51 B + 0

theorem blockEq17 (B : AdjMatrix 8) (hs : Symmetric B) (tag4 : RootTagSource B 4 Erdos23Certificate103R1H8Core.models4) :
    block17 B = Erdos23Certificate90H8Core.fast51 B tag4.tags + 0 := by
  unfold block17
  rw [tagGroup51 B hs tag4]
  rw [Erdos23Certificate90H8Core.fastOK51]

def block18 (B : AdjMatrix 8) : ℤ :=
  rawGroup53 B + 0

theorem blockEq18 (B : AdjMatrix 8) (hs : Symmetric B) (tag3 : RootTagSource B 3 Erdos23Certificate90H8Core.models3) :
    block18 B = Erdos23Certificate90H8Core.tg53 B tag3.tags + 0 := by
  unfold block18
  rw [tagGroup53 B hs tag3]

def block19 (B : AdjMatrix 8) : ℤ :=
  rawGroup54 B + 0

theorem blockEq19 (B : AdjMatrix 8) (hs : Symmetric B) (tag3 : RootTagSource B 3 Erdos23Certificate90H8Core.models3) :
    block19 B = Erdos23Certificate90H8Core.tg54 B tag3.tags + 0 := by
  unfold block19
  rw [tagGroup54 B hs tag3]

def block20 (B : AdjMatrix 8) : ℤ :=
  rawGroup6 B + 0

def block21 (B : AdjMatrix 8) : ℤ :=
  rawGroup45 B + 0

theorem score_eq_blocks (B : AdjMatrix 8) :
    score B = block0 B + (block1 B + (block2 B + (block3 B + (block4 B + (block5 B + (block6 B + (block7 B + (block8 B + (block9 B + (block10 B + (block11 B + (block12 B + (block13 B + (block14 B + (block15 B + (block16 B + (block17 B + (block18 B + (block19 B + (block20 B + (block21 B + 0))))))))))))))))))))) := by
  rw [score_eq_groups]
  unfold block0 block1 block2 block3 block4 block5 block6 block7 block8 block9 block10 block11 block12 block13 block14 block15 block16 block17 block18 block19 block20 block21
  abel

end Erdos23Certificate90H8
