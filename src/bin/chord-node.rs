use std::{env, error::Error, io};
use verified_chord::NetworkNode;

fn main() -> Result<(), Box<dyn Error>> {
    let mut args = env::args().skip(1);
    let local_id = args.next().ok_or_else(usage)?.parse()?;
    let members = args
        .map(|member| {
            let (id, address) = member.split_once('=').ok_or_else(usage)?;
            Ok::<_, Box<dyn Error>>((id.parse()?, address.parse()?))
        })
        .collect::<Result<Vec<_>, _>>()?;
    let members = members.try_into().map_err(|_| usage())?;

    NetworkNode::bind(local_id, members)?.run()?;
    Ok(())
}

fn usage() -> io::Error {
    io::Error::new(
        io::ErrorKind::InvalidInput,
        "usage: chord-node LOCAL_ID ID=IP:PORT ID=IP:PORT ID=IP:PORT ID=IP:PORT",
    )
}
