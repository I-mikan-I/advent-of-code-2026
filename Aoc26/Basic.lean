import Std.Internal.Parsec

def read_input : (filename : String) -> IO String := fun filename =>
  IO.FS.readFile $ System.FilePath.mk $ "inputs/" ++ filename
